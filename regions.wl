(* ::Package:: *)

(* ::Section:: *)
(*RegionDestroyer3000*)


Get["DiscKosky`"];
$MaxExtraPrecision = 500;



(* ::Subsection:: *)
(*Landau components and Singular*)


(* Exact irreducible components of the torus Landau locus. Singular's primdec.lib
   works over Q. For algebraic coefficients, adjoin a variable b with its minimal
   polynomial and specialize back to the original embedding after decomposition. *)

landauLift[face_,vars_,b_] := Module[{rules,coeff,irr,prim,encoded,field,poly},
	rules = CoefficientRules[face,vars];
	coeff = Values[rules];
	irr = DeleteDuplicates[Cases[coeff,Except[_Integer|_Rational]]];
	If[irr === {}, Return[{rules,0,0}]];
	If[!FreeQ[irr,_Real] || !VectorQ[irr,NumericQ], Return[$Failed]];

	(* Common case of a single quadratic field. Avoid a primitive element
	   computation for every large algebraic coefficient. *)
	prim = FirstCase[irr,Sqrt[q:(_Integer|_Rational)] :> Sqrt[Numerator[q] Denominator[q]],None,Infinity];
	If[prim =!= None, encoded = irr /. Sqrt[t_] :> b Sqrt[t/prim^2]];
	If[prim === None || !AllTrue[Values[CoefficientRules[#, {b}]]& /@ encoded,
			MatchQ[#,{(_Integer|_Rational)..}]&],
		field = ToNumberField[irr];
		If[!MatchQ[field,{__AlgebraicNumber}], Return[$Failed]];
		prim = field[[1,1]];
		encoded = AlgebraicNumberPolynomial[#,b]& /@ field
	];
	If[!AllTrue[(encoded /. b->prim) - irr, RootReduce[#] === 0&], Return[$Failed]];
	poly = FromCoefficientRules[Thread[Keys[rules] -> (coeff /. Thread[irr->encoded])],vars];
	{CoefficientRules[poly,Append[vars,b]], MinimalPolynomial[prim,b], prim}
];

(* Only generated variable names, rational numbers and nonnegative exponents
   cross the process boundary. This also handles indexed sector variables. *)
landauSingularPolynomial[rules_,names_] := StringRiffle[Map[
	Function[rule, StringRiffle[Prepend[
		MapThread[If[#2 == 0,Nothing,#1 <> "^(" <> ToString[#2] <> ")"]&, {names,First[rule]}],
		"(" <> ToString[Last[rule],InputForm] <> ")"],"*"]],rules],"+"];

landauSingularScript[n_,rules_,minpoly_,b_] := Module[{xs,names,minrules,degree},
	xs = Table["x" <> ToString[i],{i,n}];
	names = If[minpoly === 0,xs,Append[xs,"b"]];
	minrules = CoefficientRules[minpoly,{b}];
	degree = If[minpoly === 0,1,Exponent[minpoly,b]];
	If[!VectorQ[Values[Join[rules,minrules]], MatchQ[#,_Integer|_Rational]&], Return[$Failed]];
	(* Intersect the minimal primes first so that embedded components do not
	   enter the absolute decomposition. If a rational prime has just one
	   absolute component per embedding, its specialization already suffices. *)
	"LIB \"primdec.lib\";
ring r=0,(" <> StringRiffle[names,","] <> "),dp;
poly f=" <> landauSingularPolynomial[rules,names] <> ";
ideal I=f," <> If[minpoly === 0,"0",landauSingularPolynomial[minrules,{"b"}]] <> ";
int i;
for(i=1;i<=" <> ToString[n] <> ";i++){I[i+2]=diff(f,var(i));}
ideal J=sat(I,ideal(" <> StringRiffle[xs,"*"] <> "));
if(reduce(1,std(J))==0){print(\"RD3K|0\");}
else{
 list P=minAssGTZ(J);
 ideal H=P[1];
 for(i=2;i<=size(P);i++){H=intersect(H,P[i]);}
 def aux=absPrimdecGTZ(H);
 setring aux;
 int j,k,d;
 ideal Q;
 poly h;
 string row;
 print(\"RD3K|\"+string(size(absolute_primes)));
 for(j=1;j<=size(absolute_primes);j++){
  d=absolute_primes[j][2];
  if(d==" <> ToString[degree] <> " && d>1){Q=primary_decomp[j][2];}
  else{
   Q=absolute_primes[j][1];
   if(d>1){Q=std(equidimMax(Q));}
  }
  row=\"{\"+string(d);
  for(k=1;k<=size(Q);k++){
   h=Q[k];
   row=row+\",{\";
   while(h!=0){
    row=row+\"{\"+string(leadcoef(h))+\",\"+string(leadexp(h))+\"}\";
    h=h-lead(h);
    if(h!=0){row=row+\",\";}
   }
   row=row+\"}\";
  }
  print(\"RD3K|\"+row+\"}\");
 }
}
print(\"RD3K|done\");
quit;"
];

(* The startup check and the actual decomposition must use the same executable. *)
landauSingularOutput[script_String] := Module[{exe,proc,out,path},
	exe = Environment["RD3K_SINGULAR"];
	If[!StringQ[exe],
		path = Replace[Environment["PATH"],Except[_String]->""];
		exe = SelectFirst[Join[StringSplit[path,If[$OperatingSystem==="Windows",";",":"]],
				{"/opt/homebrew/bin","/usr/local/bin"}],
			FileType[FileNameJoin[{#,"Singular"}]] === File&,None];
		exe = If[exe === None,"Singular",FileNameJoin[{exe,"Singular"}]]
	];
	proc = StartProcess[{exe,"-q","--no-rc","--no-shell"}];
	If[!MatchQ[proc,_ProcessObject], Return[$Failed]];
	WithCleanup[
		WriteLine[proc,script];
		out = ReadString[proc,EndOfFile];
		If[ProcessInformation[proc,"ExitCode"] =!= 0, out = $Failed],
		If[ProcessStatus[proc] === "Running", KillProcess[proc]]
	];
	If[StringQ[out] && !StringContainsQ[out,"?"], out, $Failed]
];

landauSingularAvailableQ[] := Module[{out},
	out = Quiet[TimeConstrained[landauSingularOutput[
		"LIB \"primdec.lib\";
if(defined(sat) && defined(minAssGTZ) && defined(absPrimdecGTZ)){print(\"RD3K_READY\");}
quit;"], 3, $Failed]];
	StringQ[out] && StringContainsQ[out,"RD3K_READY"]
];

landauRunSingular[script_String] := Module[{out,rows},
	out = landauSingularOutput[script];
	If[!StringQ[out], Return[$Failed]];
	rows = StringCases[out, StartOfLine ~~ "RD3K|" ~~ row:Except["\r"|"\n"].. :> row];
	If[Length[rows] < 2 || Last[rows] =!= "done" || !StringMatchQ[First[rows],DigitCharacter..] ||
		FromDigits[First[rows]] != Length[rows]-2, Return[$Failed]];
	rows = Rest[Most[rows]];
	If[!AllTrue[rows,StringMatchQ[#,RegularExpression["[0-9,{}\\-/]+"]]&], Return[$Failed]];
	ToExpression /@ rows
];

landauUnpack[row_,vars_,minpoly_,prim_,b_] := Module[
	{z,allvars,degree,d,polys,roots,parts},
	allvars = If[minpoly === 0,Append[vars,z],Join[vars,{b,z}]];
	degree = If[minpoly === 0,1,Exponent[minpoly,b]];
	If[!MatchQ[row,{_Integer,{ {(_Integer|_Rational),__Integer}.. }..}], Return[$Failed]];
	d = First[row];
	If[d < 1 || !Divisible[d,degree] ||
		!AllTrue[Flatten[Rest[row],1],Length[#] == 1+Length[allvars]&], Return[$Failed]];
	polys = FromCoefficientRules[(Rest[#] -> First[#]& /@ #),allvars]& /@ Rest[row];
	If[d == degree && d > 1,
		If[!FreeQ[polys,z], Return[$Failed]];
		Return[{DeleteCases[Expand[polys /. b->prim],q_?NumericQ /; RootReduce[q] === 0]}]
	];
	If[Exponent[First[polys],z] != d || !FreeQ[First[polys],Alternatives@@Most[allvars]], Return[$Failed]];
	roots = RootReduce /@ (z /. Solve[First[polys] == 0,z,Cubics->False,Quartics->False]);
	If[Length[roots] != d, Return[$Failed]];
	parts = (Rest[polys] /. z->#)& /@ roots;
	If[degree > 1,
		(* In the block order used by the absolute decomposition, the top
		   dimensional part of each orbit contains a relation b = p(z).
		   Discard the conjugates with the wrong value of b. *)
		parts = DeleteCases[RootReduce[# /. b->prim],0]& /@ parts;
		parts = Select[parts,NoneTrue[#,NumericQ]&];
		If[Length[parts] != d/degree, Return[$Failed]]
	];
	parts
];

landauComponents[exactFace_,vars_List] := Module[{key={exactFace,vars},b,result},
	If[AssociationQ[$landauComponentCache] && KeyExistsQ[$landauComponentCache,key],
		Return[$landauComponentCache[key]]];
	result = Quiet[Check[TimeConstrained[Module[{lift,script,rows,parts},
		If[vars === {} || exactFace === 0 || !PolynomialQ[exactFace,vars], Return[$Failed]];
		lift = landauLift[exactFace,vars,b];
		If[lift === $Failed, Return[$Failed]];
		script = landauSingularScript[Length[vars],lift[[1]],lift[[2]],b];
		If[!StringQ[script], Return[$Failed]];
		rows = landauRunSingular[script];
		If[!ListQ[rows], Return[$Failed]];
		parts = landauUnpack[#,vars,lift[[2]],lift[[3]],b]& /@ rows;
		If[!AllTrue[parts,ListQ], Return[$Failed]];
		Flatten[parts,1]
	],15,$Failed],$Failed]];
	If[ListQ[result] && AssociationQ[$landauComponentCache],AssociateTo[$landauComponentCache,key->result]];
	result
];

(* The sampled sigma is approximate. Test each generator relative to its term
   magnitudes, rejecting both an off-locus point and an ambiguous intersection. *)
matchingLandauComponents[components_List,vars_List,sigma_List,tolerance_] := Module[
	{at,vanishes,matches},
	If[Length[sigma] != Length[vars] || !VectorQ[sigma,NumericQ] || !TrueQ[Min[Abs[sigma]] > 0], Return[{}]];
	at = Thread[vars -> N[sigma,100]];
	vanishes[g_] := Module[{terms = N[MonomialList[g,vars] /. at,100]},
		TrueQ[Abs[Total[terms]] <= tolerance Total[Abs[terms]]]
	];
	matches = Select[components,AllTrue[#,vanishes]&,2];
	If[Length[matches] == 1,matches,{}]
];


(* ::Subsection:: *)
(*Positivity by cylindrical algebraic decomposition*)


(* Feasibility of one absolute Landau component in the open positive orthant. *)

(* Load the algebra system once, outside the 20 ms direct CAD budget. *)
landauCADWarmup[] := landauCADWarmup[] = Module[{y,z},
	CylindricalDecomposition[Exists[{y,z}, y^2 + z^2 == 2 && y > 0 && z > 0], {}];
	Null
];

(* ParallelTry cancels the other evaluations in the pool on success, so only
   use an idle, local pool. Leave the caller's kernels and pending jobs alone.
   A trial returns $Failed on anything other than a definitive Boolean. *)
landauCADRace[trial_, seconds_] := Module[{started = {}, result = None},
	If[$KernelID === 0 && Parallel`Developer`Load[] === 0 &&
			Parallel`Developer`$QueueLength === 0 && ParallelKernels["RemoteKernels"] === {},
		WithCleanup[
			If[$KernelCount < 2,
				started = Quiet[TimeConstrained[LaunchKernels[2 - $KernelCount, ProgressReporting -> False], 5, {}]]
			];
			If[$KernelCount >= 2,
				result = ParallelTry[Function[gb, TimeConstrained[trial[gb], seconds, $Failed]],
					{True, False}, DistributedContexts -> None]
			],
			If[ListQ[started] && started =!= {}, CloseKernels[started]]
		]
	];
	If[result === None,
		(* No parallelism available. Give the alternate formulation first chance. *)
		result = TimeConstrained[trial[True], seconds, $Failed];
		If[!BooleanQ[result], result = TimeConstrained[trial[False], seconds, $Failed]]
	];
	If[BooleanQ[result], result, Indeterminate]
];

landauCAD[generators_List, vars_List] := landauCADResult[generators,vars]["hiddenRegionQ"];

landauCADResult[generators_List, vars_List] := Module[
	{v, polys, coeffs, algebraics, trial, result, seconds = 15, decision},
	decision[value_,stage_] := <|"hiddenRegionQ"->value,"info"->stage|>;

	(* Fresh symbols avoid definitions on a worker and make indexed variables real
	   for ComplexExpand. On real points both parts of each generator must vanish. *)
	v = Table[Unique["landauX$", Temporary], Length[vars]];
	polys = DeleteCases[generators /. Thread[vars -> v], 0];
	If[!FreeQ[polys, _Real] || !AllTrue[polys, PolynomialQ[#, v]&], Return[decision[Indeterminate,"unsupported component coefficients"]]];
	coeffs = Values[CoefficientRules[#, v]]& /@ polys;
	algebraics = DeleteDuplicates[Cases[Flatten[coeffs], Except[_Integer | _Rational]]];
	If[!AllTrue[algebraics, TrueQ[Element[#, Algebraics]]&], Return[decision[Indeterminate,"unsupported component coefficients"]]];
	If[!AllTrue[algebraics, TrueQ[Element[#, Reals]]&],
		polys = DeleteCases[Flatten[RootReduce[ComplexExpand[ReIm[#]]]& /@ polys], 0];
		coeffs = Values[CoefficientRules[#, v]]& /@ polys
	];
	If[polys === {}, Return[decision[True,"unconstrained component"]]];
	If[AnyTrue[coeffs, Function[c, c =!= {} && (TrueQ[Min[c] > 0] || TrueQ[Max[c] < 0])]],
		Return[decision[False,"one-sign component generator"]]
	];

	(* Quantify every coordinate, so CAD itself must return True or False.
	   The function sent to the workers is self-contained. *)
	trial = With[{ps = polys, xs = v}, Function[gb, Quiet[Check[
		Module[{basis, condition, answer},
			basis = If[gb, GroebnerBasis[ps, xs, MonomialOrder -> DegreeReverseLexicographic], ps];
			If[!ListQ[basis] || basis === {}, Return[$Failed]];
			condition = And @@ Join[Thread[xs > 0], Thread[basis == 0]];
			answer = CylindricalDecomposition[Exists[xs, Evaluate[condition]], {}];
			If[BooleanQ[answer], answer, $Failed]
		], $Failed]]]];

	landauCADWarmup[];
	result = TimeConstrained[trial[False], 0.020, $Aborted];
	Which[
		BooleanQ[result], decision[result,"component CAD"],
		(* A time-limited probe cannot resume. Restart direct CAD alongside GB + CAD. *)
		result === $Aborted, decision[landauCADRace[trial, seconds],"component CAD with delayed GB"],
		True, result = TimeConstrained[trial[True], seconds, $Failed];
			decision[If[BooleanQ[result], result, Indeterminate],"component GB + CAD"]
	]
];


(* ::Subsection:: *)
(*Startup and kinematic sampling*)


analyzeRegions::nosingular = "RD3K could not find or run Singular with primdec.lib. The CAD fallback and some region codimension checks require it. Install Singular or set RD3K_SINGULAR to the executable path. Other tests remain available.";
If[!landauSingularAvailableQ[], Message[analyzeRegions::nosingular]];


(* Finds a rational point inside region close to the hypersurface letter == 0, with |letter| ~ 10^-PrecisionDigits.
   The hypersurface is intersected with lines a + t b through random points a of the region, alternating random
   directions b with coordinate directions (vary one variable, keep the others fixed): on each line the
   letter is a univariate polynomial in t, whose real roots Solve[..., Reals] finds exactly and completely.
   The point is then moved off the root along the line, which fixes the size and sign of delta.
   Returns <|"point" -> rules, "delta" -> letter at point, "tries" -> lines used|>, or $Failed.
   Options:
     "RegionBound"     base points a are drawn from region && -bound < vars < bound (the line itself is unbounded)
     "PrecisionDigits" target |delta| ~ 10^-PrecisionDigits
     "Side"            +1: delta > 0, -1: delta < 0, Automatic: random sign
     "MaxTries"        number of random lines to try *)
Options[findEvaluationPoint] = {"RegionBound"->10^0,"PrecisionDigits"->10,"Side"->Automatic,"MaxTries"->100};
findEvaluationPoint[region_, letter_, opts : OptionsPattern[]]:=Module[
	{
		bound,digits,side,maxTries,vars,n,inRegion,bases,a,b,t,p,dp,roots,cands,slope,sgn,eps,prec,tr,sub,try=0
	},

	{bound,digits,side,maxTries} = OptionValue[{"RegionBound","PrecisionDigits","Side","MaxTries"}];

	(*region variables: plain symbols and indexed ones such as M[3]*)
	vars = Union[letter // Variables, Cases[region, (x_Symbol /; Context[x] =!= "System`") | (h_Symbol[__?NumericQ] /; Context[h] =!= "System`"), {0, Infinity}]];
	n = vars // Length;
	inRegion[pt_] := TrueQ[region // ReplaceAll[vars -> pt // Thread]];

	(* base points strictly inside the (full-dimensional) region, drawn all at once; rejection sampling as fallback *)
	bases = Quiet @ RandomPoint[ImplicitRegion[And[region, -bound < vars < bound // Thread // Apply[And]], vars//Evaluate], maxTries];
	If[!MatrixQ[bases, NumericQ],
		bases = Select[RandomReal[{-bound, bound}, {1000 maxTries, n}], inRegion, maxTries]
	];
	bases = Select[Rationalize[#, bound/1000]& /@ bases, inRegion];
	If[bases === {},
		Print["Error: Unable to find any point inside the region. Try increasing the \"RegionBound\" option."];
		Return[$Failed, Module]
	];

	Do[
		try++;
		(* alternate random directions with coordinate directions (solve for one variable, the others fixed) *)
		b = If[OddQ[try], RandomInteger[{-100, 100}, n], UnitVector[n, RandomInteger[{1, n}]]];
		p = letter // ReplaceAll[vars -> a + t b // Thread] // Expand;
		If[Exponent[p, t] < 1, Continue[]];
		dp = D[p, t];
		roots = Cases[Solve[p == 0, t, Reals], {_ -> r_} :> r];   (* all real roots on the line, exact *)
		cands = Reap[Do[
			slope = N[dp /. t -> r, 30];
			If[slope == 0, Continue[]];   (* multiple root: tangent line, or singular point of the letter *)
			sgn = If[side === Automatic, RandomChoice[{-1, 1}], side] Sign[slope];
			eps = 10^-digits/Abs[slope];   (* step along the line giving |delta| ~ 10^-digits *)
			prec = Ceiling[digits + 15 + Log10[Abs[slope]] + Log10[1 + Abs[N[r]]]];
			tr = Rationalize[N[r, prec] + sgn eps, eps/1000];
			sub = vars -> a + tr b // Thread;
			If[TrueQ[region // ReplaceAll[sub]], Sow[<|"point"->sub, "delta"->(letter // ReplaceAll[sub]), "tries"->try|>]],
			{r, roots}]][[2]];
		If[cands =!= {}, Return[RandomChoice[First[cands]], Module]],
		{a, bases}
	];

	Print["Error: No point found on ", try, " random lines. The region and letter == 0 may not intersect, or the real zeros of the letter may be lower-dimensional there; FindInstance[region && letter == 0, vars, Reals] decides this exactly."];
	Return[$Failed];
];


(* Second kinematic point for reading exponents as slopes: one variable of the letter is moved (Newton steps from the
   first point) so that the letter becomes ~ lambda delta1, with the same sign; all other kinematics stay fixed, so the
   O(1) prefactors of the critical points agree at the two points up to O(delta1).
   Returns <|"point" -> rules, "delta" -> letter at the new point|>. *)
secondEvaluationPoint[letter_,subPointData_,lambda_]:=Module[
	{
		pt,delta1,v,v1,L,dL,x,vNew,newPt
	},

	pt = subPointData["point"];
	delta1 = subPointData["delta"];
	v = pt[[All,1]] // SelectFirst[#,(D[letter,#] // ReplaceAll[pt])=!=0&]&;
	v1 = v // ReplaceAll[pt];
	L = letter // ReplaceAll[DeleteCases[pt,v->_]];
	dL = D[L,v];

	x = SetPrecision[v1,400];
	Do[x = x - ((L /. v->x) - lambda delta1)/(dL /. v->x),{30}];
	vNew = Rationalize[x,Abs[lambda delta1/(dL /. v->v1)]/10^6];
	newPt = pt // ReplaceAll[(v->v1)->(v->vNew)];

	Return[<|"point"->newPt,"delta"->(letter // ReplaceAll[newPt])|>];
];


(* exponent of |value| between the two points: d log|value| / d log|delta| *)
logSlope[value1_,value2_,delta1_,delta2_]:=(Log[Abs[value2]]-Log[Abs[value1]])/(Log[Abs[delta2]]-Log[Abs[delta1]]);

(* exponents are rationals with small denominators (Puiseux): the nearest one with denominator <= 6 within 10^-3, else Indeterminate *)
toRational[s_]:=Module[{den = Range[6] // SelectFirst[#,Abs[s-Round[s #]/#]<10^-3&]&},
	If[MissingQ[den],Indeterminate,Round[s den]/den]
];
ratDistance[s_]:=Table[Abs[s-Round[s q]/q],{q,1,6}] // Min;


(* Pairs each critical point at delta1 with its continuation at delta2. The right partner has every log-slope at a
   small-denominator rational and the same phase in every coordinate; pairs are taken greedily from the best score.
   Returns {{index at delta1, index at delta2, score}, ...}, sorted by the first index. *)
pairCriticalPoints[cps1_,cps2_,delta1_,delta2_]:=Module[
	{
		v1,v2,score,pairs={},rows,cols,m,pos
	},

	Block[{$MaxExtraPrecision = Max[$MaxExtraPrecision,2000]},
		v1 = cps1 // Map[N[#[[All,2]],200]&];
		v2 = cps2 // Map[N[#[[All,2]],200]&];
	];
	score = Table[
		Total[ratDistance /@ logSlope[v1[[i]],v2[[j]],delta1,delta2]] + Total[Abs[Arg[v2[[j]]/v1[[i]]]]]
	,
		{i,1,v1//Length},{j,1,v2//Length}
	];

	rows = Range[v1//Length];
	cols = Range[v2//Length];
	While[rows=!={} && cols=!={},
		m = score[[rows,cols]] // Min;
		pos = score[[rows,cols]] // Position[#,m]& // First;
		AppendTo[pairs,{rows[[pos[[1]]]],cols[[pos[[2]]]],N[m,3]}];
		rows = Delete[rows,pos[[1]]];
		cols = Delete[cols,pos[[2]]];
	];

	Return[pairs // SortBy[#,First]&];
];


(* "Diophantine" is passed to every DiscKosky call; if any of them fails the calculation is aborted ($Failed).
   "Regulated"->True (default): a single ideal on all variables, the critical points of prod x_i^nu_i G^-1 (D/2 absorbed into nu),
     {1 - x0 G, nu_i G - x_i dG/dx_i}; no sector search and no unregulated/regulated count check.
   "RegulatedPoint": Automatic (random positive rationals) or the list {nu_1, ..., nu_n}; the same nu is used at both points *)
Options[solveCriticalPoints] = {"Lambda"->10^-10,"Diophantine"->True,"Regulated"->True,"RegulatedPoint"->Automatic};

(*new solver: use msolve to build the GB in degrevlex, then convert to lex with mathematica. then send to solve*)
(*could also edit DiscKosky to allow a Lex basis directly, but Mathematica seems fast at converting for now*)
(*msolve over Q occasionally returns a wrong basis, different on each call: 8 of 20 calls on one system with ~1000-digit
  coefficients. The wrong ones seen so far are inconsistent: not {1} themselves, but their lex basis is {1}, so Solve finds
  nothing. Such a call is retried, up to "MaxTries" times, and $Failed is returned if none gives a consistent basis.
  A basis that is {1} straight from msolve is taken as a genuinely empty system.*)
Options[solve] = {"MaxTries"->5};
solve[system_, vars_, opts:OptionsPattern[]] := Module[{gbms, gblex},
	Do[
		gbms = GroebnerBasisMS[system, vars, "Modulus" -> 0];
		If[gbms === $Failed, Continue[]];
		If[gbms === {1}, Return[{}, Module]];
		gblex = GroebnerBasis[gbms, vars];
		If[gblex =!= {1}, Return[Solve[gblex == 0, vars], Module]];
	,
		{OptionValue["MaxTries"]}
	];
	Print["Error: msolve gave no consistent Groebner basis in ", OptionValue["MaxTries"], " tries."];
	Return[$Failed, Module];
];

solveCriticalPoints[gpol_,vars_,letter_,subPointData_,opts:OptionsPattern[]]:=Module[
	{
		escapingSectorVars,subs,gs,systems,sols,x0,validityCheck,
		subPointData2,gs2,systems2,sols2,pairs,diophantine,sectorCounts,
		regulated,nu,criticalSystem
	},

	diophantine = OptionValue["Diophantine"];
	regulated = OptionValue["Regulated"] // TrueQ;

	If[regulated,
		(*regulators: random positive rationals with distinct prime denominators, or the values given*)
		nu = OptionValue["RegulatedPoint"];
		If[nu === Automatic,
			nu = RandomInteger[{1,30},vars//Length] / RandomSample[Prime[Range[4,Max[25,(vars//Length)+3]]],vars//Length]
		];
		If[(VectorQ[nu,NumericQ] && Length[nu]==Length[vars]) // Not,
			Print["Error: \"RegulatedPoint\" must be Automatic or a list of ",vars//Length," numbers."];
			Return[$Failed]
		];
		nu = nu // Rationalize[#,0]&;

		(*one ideal on all variables*)
		escapingSectorVars = {vars};
		subs = {{}};
	,
		sectorCounts = {
			CountSectorsUnregulated[gpol,vars,{},"Diophantine"->diophantine],
			CountSectorsRegulated[gpol,vars,{},"Diophantine"->diophantine],
			CountSectorsUnregulated[gpol,vars,{},"Constraint"->letter,"Diophantine"->diophantine],
			CountSectorsRegulated[gpol,vars,{},"Constraint"->letter,"Diophantine"->diophantine]
		};
		If[sectorCounts // AnyTrue[#,FailureQ]&,
			Print["Error: DiscKosky sector counting failed (\"Diophantine\"->",diophantine,"), calculation aborted. Try again with \"Diophantine\"->",diophantine // Not,"."];
			Return[$Failed]
		];

		validityCheck = And[sectorCounts[[1,1]]==sectorCounts[[2]],sectorCounts[[3,1]]==sectorCounts[[4]]];
		If[validityCheck // TrueQ // Not, Print["Error: unregulated critical point behaviour not smooth."]; Return[$Failed]];

		(* DiscKosky returns {total, counts, sectors}. Test the full sector at generic kinematics. *)
		If[MemberQ[Pick[sectorCounts[[1,3]], sectorCounts[[1,2]], 0], Sort[vars]],
			Print["Warning: The top sector is reducible and has no master integrals. " <>
				"Unregulated critical points describe the basis of master integrals. " <>
				"These integrals may have different types of regions from the full integral."]
		];

		escapingSectorVars = FindSingularitySectors[gpol,vars,{letter},1,"CheckCriticalPointValidity"->False,"Diophantine"->diophantine];
		If[escapingSectorVars // ListQ // Not,
			Print["Error: FindSingularitySectors failed (\"Diophantine\"->",diophantine,"), calculation aborted. Try again with \"Diophantine\"->",diophantine // Not,"."];
			Return[$Failed]
		];
		(*no sector has critical points that approach the letter (it is not a Landau singularity of any sector): nothing
		  escapes. Return no sectors rather than going on with an empty sector list (subs = {} made gs the polynomial itself,
		  and every later step indexed into its terms)*)
		If[escapingSectorVars === {},
			Return[<|"sectors"->{},"gpols"->{},"critPoints"->{},
				"kinData2"->secondEvaluationPoint[letter,subPointData,OptionValue["Lambda"]],"gpols2"->{},"critPoints2"->{},
				"pairingScores"->{},"RegulatedPoint"->None|>]
		];
		subs = escapingSectorVars // Map[Complement[vars,#]&] // Map[# -> 0& /* Thread];
	];

	(*critical-point ideal of a sector polynomial g in the variables v: unregulated {1 - x0 g, dg/dv_i},
	  regulated {1 - x0 g, nu_i g - v_i dg/dv_i}. The gradient is taken variable by variable: for the sector with no
	  variables (every x_i = 0, listed when G at the origin vanishes on the letter) D[g,{{}}] is g itself, not {}*)
	criticalSystem[g_,v_] := Module[{grad = D[g,#]& /@ v},
		If[regulated, {1-x0*g}~Join~(nu*g - v*grad), {1-x0*g}~Join~grad]
	];

	gs = gpol // ReplaceAll[subs] // ReplaceAll[subPointData["point"]] // Factor; (*gpol edits here*)
	systems = Table[criticalSystem[gs[[i]],escapingSectorVars[[i]]],{i,1,gs//Length}];

	PrintTemporary["solving the critical points analytically at the numerical point"];
	(*Monitor[sols = Table[Solve[systems[[i]]==0,{x0}~Join~escapingSectorVars[[i]]],{i,1,gs//Length}],StringJoin[ToString[i],"/",ToString[gs//Length]]];*)
	Monitor[sols = Table[solve[systems[[i]],{x0}~Join~escapingSectorVars[[i]]],{i,1,gs//Length}],StringJoin[ToString[i],"/",ToString[gs//Length]]];
	If[MemberQ[sols,$Failed], Print["Error: solving for the critical points failed at the first point, calculation aborted."]; Return[$Failed]];

	(*the same critical points at a second point closer to the letter, so that exponents can be read as slopes*)
	subPointData2 = secondEvaluationPoint[letter,subPointData,OptionValue["Lambda"]];
	gs2 = gpol // ReplaceAll[subs] // ReplaceAll[subPointData2["point"]] // Factor;
	systems2 = Table[criticalSystem[gs2[[i]],escapingSectorVars[[i]]],{i,1,gs2//Length}];

	PrintTemporary["solving the critical points at the second point"];
	(*Monitor[sols2 = Table[Solve[systems2[[i]]==0,{x0}~Join~escapingSectorVars[[i]]],{i,1,gs2//Length}],StringJoin[ToString[i],"/",ToString[gs2//Length]]];*)
	Monitor[sols2 = Table[solve[systems2[[i]],{x0}~Join~escapingSectorVars[[i]]],{i,1,gs2//Length}],StringJoin[ToString[i],"/",ToString[gs2//Length]]];
	If[MemberQ[sols2,$Failed], Print["Error: solving for the critical points failed at the second point, calculation aborted."]; Return[$Failed]];

	(*pair each critical point with its continuation and put both lists in the same order*)
	pairs = Table[pairCriticalPoints[sols[[i]],sols2[[i]],subPointData["delta"],subPointData2["delta"]],{i,1,sols//Length}];
	Do[
		If[Length[sols[[i]]]=!=Length[sols2[[i]]],
			Print["Warning: sector ",escapingSectorVars[[i]]," has ",Length[sols[[i]]]," critical points at the first point and ",Length[sols2[[i]]]," at the second. Something has gone wrong. Try again"];
			Return[$Failed,Module]
		];
		If[Max[pairs[[i]][[All,3]]]>10^-3,
			Print["Warning: poor pairing in sector ",escapingSectorVars[[i]],", worst score ",Max[pairs[[i]][[All,3]]]]
		];
	,
		{i,1,sols//Length}
	];
	sols = Table[sols[[i]][[pairs[[i]][[All,1]]]],{i,1,sols//Length}];
	sols2 = Table[sols2[[i]][[pairs[[i]][[All,2]]]],{i,1,sols2//Length}];

	Return[<|
		"sectors"->escapingSectorVars,"gpols"->gs,"critPoints"->sols,
		"kinData2"->subPointData2,"gpols2"->gs2,"critPoints2"->sols2,
		"pairingScores"->pairs[[All,All,3]],
		"RegulatedPoint"->If[regulated,nu,None]
	|>];
];


(* The identity component of T_f is cut out by the saturated row lattice of the exponent differences D.
   Hermite decomposition gives U.Transpose[D] = H with U unimodular and r nonzero rows of H at the top.
   The first r columns of Inverse[U] thus span the rational row space of D and extend to an integer basis
   of Z^n. Shorten these generators to limit amplification of numerical phase errors. *)
connectedPhaseBasis[exponents_List] := Module[{differences,transform,h,r},
	If[Length[exponents] < 2, Return[{}]];
	differences = (# - First[exponents])& /@ Rest[exponents];
	{transform,h} = HermiteDecomposition[Transpose[differences]];
	r = Count[h,Except[{0 ..}]];
	If[r == 0, {}, LatticeReduce[Take[Transpose[Inverse[transform]],r]]]
];


(* On a stationary zero of f = f_l + f_h, Euler's identity gives
   h f - x.grad f = (h-l) f_l = 0. For a graph the lower part is the surviving U.
   Checking its sign also works after multiplying by an overall scalar or monomial. *)
survivingUQ[rules_List] := Module[{parts,lower},
	parts = GroupBy[rules, Total[First[#]]& -> Last];
	If[Length[parts] =!= 2, Return[False]];
	lower = parts[Min[Keys[parts]]];
	AllTrue[lower, TrueQ[# > 0]&] || AllTrue[lower, TrueQ[# < 0]&]
];

(* Only the component reached by sigma is relevant. In particular, CAD on the
   union could return True because of a different component. *)
componentAlphaTest[face_,vars_,sigma_,info_] := Module[{components,matched,answer},
	components = landauComponents[face,vars];
	If[!ListQ[components],
		Return[<|"hiddenRegionQ"->Indeterminate,"info"->info<>", component decomposition failed"|>]];
	matched = matchingLandauComponents[components,vars,sigma,10^-12];
	If[Length[matched] =!= 1,
		Return[<|"hiddenRegionQ"->Indeterminate,"info"->info<>", no unique component at sigma"|>]];
	answer = landauCADResult[First[matched],vars];
	<|"hiddenRegionQ"->answer["hiddenRegionQ"],"info"->info<>", "<>answer["info"]|>
];

(* The numerical kernel only proposes a plane. Row reduction expresses it in
   free coordinates, so a rational plane can be recovered even when the SVD
   basis and sigma are complex. Anything we cannot certify goes to Singular. *)
landauAffineTest[grad_,hessian_,vars_,s_,kernel_] := Module[
	{n=Length[vars],d=Last[Dimensions[kernel]],tol=10^-12,rationalQ,basis,free,offset,
		plane,sub,point,lp,witness,info},
	If[!FreeQ[grad,_Real], Return[$Failed]];
	rationalQ[q_] := MatchQ[q,_Integer|_Rational];
	basis = Rationalize[Chop[RowReduce[Transpose[kernel],Tolerance->tol],tol],tol];
	If[!MatrixQ[basis,rationalQ], Return[$Failed]];
	free = First[FirstPosition[#,Except[0],{0},{1},Heads->False]]& /@ basis;
	If[MemberQ[free,0] || basis[[All,free]] =!= IdentityMatrix[d], Return[$Failed]];
	offset = Rationalize[Chop[s - s[[free]] . basis,tol Max[Abs[s]]],tol Max[Abs[s]]];
	If[!VectorQ[offset,rationalQ], Return[$Failed]];

	(* Match the sampled branch coordinate by coordinate. Check f and every
	   derivative identically, then certify the dimension at one exact point
	   on the plane. This also excludes a proper subplane of a larger locus. *)
	point = offset + Rationalize[s[[free]],0] . basis;
	If[!FreeQ[point,_Real] || !TrueQ[Max[Abs[(point-s)/s]] < tol], Return[$Failed]];
	plane = offset + vars[[free]] . basis;
	sub = Thread[vars->plane];
	If[!AllTrue[grad, Expand[# /. sub] === 0&] ||
		MatrixRank[hessian /. Thread[vars->point]] =!= n-d, Return[$Failed]];

	(* Maximize the minimum coordinate t, capped at 1 for unbounded planes.
	   With a real rational parametrization this LP is feasible and exact. *)
	lp = LinearProgramming[Append[ConstantArray[0,d],-1],
		Join[Transpose[basis],ConstantArray[-1,{n,1}],2], -offset,
		Append[ConstantArray[{-Infinity,Infinity},d],{-Infinity,1}], Method->"Simplex"];
	If[!VectorQ[lp,rationalQ] || Length[lp] =!= d+1, Return[$Failed]];
	witness = offset + Most[lp] . basis;
	If[Min[witness] < Last[lp], Return[$Failed]];
	info = "affine dim "<>ToString[d]<>", linear, ";
	If[Last[lp] > 0,
		<|"hiddenRegionQ"->True,"info"->info<>"positive point "<>ToString[InputForm[witness]],"codimension"->n-d|>,
		<|"hiddenRegionQ"->False,"info"->info<>"no positive point"|>]
];

(* Alpha-positivity of the Landau locus f = grad f = 0 in the torus.
   Keep sigma in the original chart, since L need not be a cone.
   The connected action preserves the component through sigma. Failure of
   the phase test excludes only that orbit unless it fills the component. *)
tangentSpaceAlphaTest[face_,vars_,sigma_]:=Module[
	{
		n,s,sScale,eqs,grad,hessian,J,u,w,v,singularValues,rank,nullity,nullSpace,randomPoints,
		residual,jacScale,noise,info,affine,
		rules,phaseBasis,dimTf,phases,phaseSpread,phasePass,r
	},

	n = Length[vars];
	s = N[sigma,100];
	If[n == 0 || Length[s] =!= n || !VectorQ[s,NumericQ] || !TrueQ[Min[Abs[s]] > 0],
		Return[<|"hiddenRegionQ"->Indeterminate,"info"->"sigma off the locus (outside the torus)"|>]];
	sScale = Max[Abs[s]];
	grad = Append[D[face,{vars}],face];
	eqs = Append[vars Most[grad],face];
	residual[y_] := Max[Table[
		If[eqs[[i]] === 0, 0, Abs[eqs[[i]] /. Thread[vars->y]] / Max[10^-300, Total[Abs[MonomialList[eqs[[i]],vars] /. Thread[vars->y]]]]],
		{i,Length[eqs]}]] // N[#,10]&;
	r = residual[s];
	If[!TrueQ[r < 10^-12],
		Return[<|"hiddenRegionQ"->Indeterminate,"info"->"sigma off the locus (residual "<>ToString[InputForm[N[r,3]]]<>")"|>]];

	rules = CoefficientRules[face,vars];
	If[survivingUQ[rules],
		Return[<|"hiddenRegionQ"->False,"info"->"surviving U terms (Euler identity)"|>]];

	phaseBasis = connectedPhaseBasis[Keys[rules]];
	dimTf = n - Length[phaseBasis];
	phases = Abs[s]/s;
	phaseSpread = Max[0, Abs[Arg[Times@@(phases^#)]]& /@ phaseBasis] // N[#,10]&;
	phasePass = TrueQ[phaseSpread < 10^-8];
	info = "connected phase spread " <> ToString[InputForm[N[phaseSpread,3]]];
	If[phasePass && TrueQ[residual[Abs[s]] < 10^-12],
		Return[<|"hiddenRegionQ"->True,"info"->info<>", positive point "<>ToString[InputForm[N[Abs[s],20]]]|>]];

	(* Compare singular values with the scale of the individual terms. All
	   entries can cancel simultaneously at a singular point. *)
	noise = Max[10^-20, Sqrt[r]];
	hessian = D[Most[grad],{vars}];
	jacScale = Max[10^-300, Max[Map[Total[Abs[MonomialList[#,vars] /. Thread[vars->Abs[s]]]]&, hessian, {2}]]] // N[#,10]&;
	J = hessian /. Thread[vars->s] // N[#,100]&;
	{u,w,v} = SingularValueDecomposition[J];
	singularValues = Diagonal[w];
	rank = Count[singularValues,_?(# > noise jacScale&)];

	(* dim T_f <= dim component <= Hessian nullity, even if the Landau
	   equations are non-reduced. Equality of the bounds settles the orbit. *)
	nullity = n - rank;
	If[rank > 0 && nullity == dimTf && TrueQ[phaseSpread >= 10^-8],
		Return[<|"hiddenRegionQ"->False,"info"->info<>", Hessian nullity = dim T_f = "<>ToString[dimTf]|>]];
	If[rank == 0 || nullity <= dimTf,
		Return[componentAlphaTest[face,vars,s,"inconclusive Hessian rank"]]];

	(* Samples can rule out this candidate, never establish the identity.
	   The actual component could still be a smaller affine space. *)
	nullSpace = v[[All,rank+1;;n]];
	randomPoints = BlockRandom[SeedRandom[1];
		Table[s + sScale nullSpace . (RandomReal[{-1,1},nullity,WorkingPrecision->100] + I RandomReal[{-1,1},nullity,WorkingPrecision->100]), {3}]];
	If[AllTrue[randomPoints, TrueQ[residual[#] < Max[10^-15,noise]]&],
		affine = Quiet[Check[TimeConstrained[landauAffineTest[grad,hessian,vars,s,nullSpace],1,$Failed],$Failed]];
		If[AssociationQ[affine], Return[affine]]
	];
	componentAlphaTest[face,vars,s,"affine test inconclusive"]
];


(* secondEvaluationPoint varies one kinematic coordinate v. Recover the
   exact nearby root v0 of the letter on that line. Replacing v by
   v0 + Sign[delta] eps / letter'(v0) preserves every leading coefficient
   in eps = |delta|, including those of terms vanishing at v0. *)
letterPath[letter_,pd1_,pd2_,eps_] := Module[{v,line,roots,nearest,root,slope},
	v = Select[pd1["point"][[All,1]], (# /. pd1["point"]) =!= (# /. pd2["point"])&];
	If[Length[v] =!= 1, Return[$Failed]];
	v = First[v];
	line = letter /. DeleteCases[pd2["point"],v->_];
	roots = v /. Solve[line == 0,v,Reals];
	If[!VectorQ[roots,NumericQ] || roots === {}, Return[$Failed]];
	nearest = MinimalBy[roots, Abs[N[RootReduce[# - (v /. pd2["point"])],80]]&];
	If[Length[nearest] =!= 1, Return[$Failed]];
	root = First[nearest];
	slope = RootReduce[D[line,v] /. v->root];
	If[!TrueQ[Abs[slope] > 0], Return[$Failed]];
	pd2["point"] /. (v->_) -> (v->root + Sign[pd2["delta"]] eps/slope)
];

(* Return rules indexed by the powers of the sector variables and then eps.
   The exact initial form is essential for decomposition. Even a tiny
   perturbation from fitting two samples can destroy an entire component. *)
sectorTerms[gpol_,vars_,sector_,path_,eps_] := Module[{poly,z,rules,den,shift=0},
	If[path === $Failed, Return[$Failed]];
	poly = gpol /. Thread[Complement[vars,sector]->0] /. path;
	z = Append[sector,eps];
	(* A common kinematic denominator shifts the order of G. Its leading
	   coefficient is a nonzero scalar, immaterial on the Landau locus. *)
	If[!PolynomialQ[poly,z],
		poly = Together[poly];
		den = Denominator[poly];
		poly = Numerator[poly];
		If[!PolynomialQ[poly,z] || !PolynomialQ[den,eps] ||
			!FreeQ[den,Alternatives@@sector], Return[$Failed]];
		shift = Exponent[den,eps,Min]
	];
	rules = CoefficientRules[poly,z];
	If[shift =!= 0, rules = MapAt[#-shift&,rules,{All,1,-1}]];
	Select[MapAt[If[IntegerQ[#] || Head[#] === Rational, #, RootReduce[#]]&,rules,{All,2}],Last[#] =!= 0&]
];

(* For callers providing only a pair of specialized polynomials, infer
   coefficient orders and extrapolate the rescaled coefficients as before. *)
sampledSectorTerms[g1_,g2_,vars_,d1_,d2_] := Module[{r1,r2,c1,c2,orders,coeffs},
	r1 = CoefficientRules[g1,vars];
	r2 = Association[CoefficientRules[g2,vars]];
	If[Sort[Keys[r1]] =!= Sort[Keys[r2]], Return[$Failed]];
	c1 = Values[r1];
	c2 = r2 /@ Keys[r1];
	orders = toRational /@ logSlope[c1,c2,d1,d2];
	If[MemberQ[orders,Indeterminate], Return[$Failed]];
	coeffs = (d1 c2/Abs[d2]^orders - d2 c1/Abs[d1]^orders)/(d1-d2);
	Thread[MapThread[Append,{Keys[r1],orders}]->coeffs]
];



(* ::Subsection:: *)
(*Overall region powers in regulated mode*)


(* Logarithmic Hessian of the integrand, up to the constant -d/2. The
   critical equations use the sampled regulators with d/2 absorbed.
   Use x0 = 1/G from the same root to avoid cancellation in G(x). *)
criticalPointM[hessian_,vars_,regulators_,cp_] := Module[{x=Rest[cp]},
	First[cp] Outer[Times,x,x] (hessian /. Thread[vars->x]) +
		DiagonalMatrix[regulators] - Outer[Times,regulators,regulators]
];

(* The determinant power gives -2 Sum[v_j]. The ordered singular values
   provide a consistency check on the numerical slopes. *)
regionHessianPowers[matrices_,deltas_] := Module[{n=Length[First[matrices]],values,powers},
	values = Prepend[SingularValueList[#,n,Tolerance->0],Abs[Det[#]]]& /@ matrices;
	If[Dimensions[values] =!= {2,n+1} || !MatrixQ[values,NumericQ] ||
		!TrueQ[Min[values] > 0] || Min[Precision /@ Flatten[values]] < 6, Return[$Failed]];
	powers = toRational /@ logSlope[values[[1]],values[[2]],deltas[[1]],deltas[[2]]];
	If[MemberQ[powers,Indeterminate] || First[powers] =!= Total[Rest[powers]], $Failed, powers]
];

(* The Hessian rank is only a lower bound on codimension. The symmetry
   orbit gives an upper bound. When they differ, use the same torus
   component as in the positivity test. Its codimension is the minimum
   number of variables meeting every leading monomial of a Groebner basis. *)
regionCodimension[face_,vars_,sigma_,rank_] := Module[{parts,match,prime,gb,supports},
	If[rank == Length[connectedPhaseBasis[Keys[CoefficientRules[face,vars]]]], Return[rank]];
	parts = landauComponents[face,vars];
	If[!ListQ[parts], Return[$Failed]];
	(* With only one component the choice is automatic, even when a
	   fractional correction makes the leading point converge slowly. *)
	match = If[Length[parts] == 1, parts, matchingLandauComponents[parts,vars,sigma,10^-12]];
	If[Length[match] =!= 1, Return[$Failed]];
	prime = First[match];
	(* The number of generators is another upper bound. *)
	If[Length[prime] == rank, Return[rank]];
	gb = GroebnerBasis[prime,vars,MonomialOrder->DegreeReverseLexicographic];
	If[!ListQ[gb] || gb === {}, Return[$Failed]];
	supports = (Flatten[Position[First[Keys[CoefficientRules[#,vars,DegreeReverseLexicographic]]],_?Positive]]&) /@ gb;
	Do[If[AnyTrue[Subsets[Range[Length[vars]],{c}],
		Function[indices,AllTrue[supports,Intersection[indices,#] =!= {}&]]], Return[c,Module]],
		{c,1,Length[vars]}];
	$Failed
];

(* At a pinch, lambda^kappa M tends to a nonzero scalar times X.H_R.X
   with X = diag(sigma). Thus precisely rank(H_R) singular values have
   power -kappa. Additional, slower growing modes indicate nesting only
   when H_R is nondegenerate normal to the selected Landau component. *)
hiddenRegionScaling[face_,vars_,sigma_,kappa_,basePower_,matrices_,deltas_,knownCodim_:Automatic] := Module[
	{powers,detPower,modes,rank,codim,type,unknown=<|"type"->"unresolved","eR"->Indeterminate|>},
	If[!TrueQ[kappa > 0], Return[unknown]];
	powers = Quiet[Check[regionHessianPowers[matrices,deltas],$Failed]];
	If[powers === $Failed, Return[unknown]];
	detPower = First[powers];
	modes = Rest[powers];
	If[Min[modes] < -kappa, Return[unknown]];
	rank = Count[modes,-kappa];
	(* A nonzero face has codimension at least one. The determinant
	   formula need not hold for a degenerate limiting critical point. *)
	If[rank == 0, Return[<|"type"->"hidden (degenerate)","eR"->Indeterminate|>]];
	codim = If[IntegerQ[knownCodim],knownCodim,
		Quiet[Check[TimeConstrained[regionCodimension[face,vars,sigma,rank],15,$Failed],$Failed]]];
	If[!IntegerQ[codim] || codim < rank, Return[unknown]];
	If[codim > rank, Return[<|"type"->"hidden (degenerate)","eR"->Indeterminate|>]];
	If[Max[modes] > 0, Return[unknown]];
	(* For a simple pinch the determinant term reduces to c_R kappa/2. *)
	type = If[detPower == -codim kappa, "hidden (simple)", "hidden (nested)"];
	<|"type"->type,"eR"->Expand[basePower - detPower/2]|>
];


(* cp1 and cp2 continue the same solution. The first entry is always x0 = 1/G.
   Non-escaping means the entire vector vanishes, including a0. Every other
   vector must pass through the minimum-weight comparison. *)
analyseCriticalPoint[cp1_,cp2_,gpol1_,gpol2_,vars_,delta1_,delta2_,terms_:Automatic,scaling_:None]:=Module[
	{cpdata1,cpdata2,a,rules,weights,expected,leadingValue,face,alphaTest,point,basePower,data,extra},

	Block[{$MaxExtraPrecision = Max[$MaxExtraPrecision,2000]},
		cpdata1 = N[cp1[[All,2]],200];
		cpdata2 = N[cp2[[All,2]],200]
	];
	a = toRational /@ logSlope[cpdata1,cpdata2,delta1,delta2];
	point[verdict_,reason_,data_:<|"type"->"unresolved","eR"->Indeterminate|>] := Join[
		<|"hiddenRegionQ"->verdict,"reason"->reason,"exponents"->a|>,
		If[scaling === None, <||>, data]
	];
	If[MemberQ[a,Indeterminate], Return[point[Indeterminate,"exponent not resolved"]]];
	If[a === ConstantArray[0,Length[a]],
		Return[point[False,"expected scaling point",<|"type"->"hard","eR"->0|>]]];

	rules = If[terms === Automatic, sampledSectorTerms[gpol1,gpol2,vars,delta1,delta2], terms];
	If[!ListQ[rules] || rules === {}, Return[point[Indeterminate,"term size not resolved"]]];
	weights = Keys[rules] . Append[Rest[a],1];
	expected = Min[weights];
	(* e_R = Sum[a_i] + d a0/2 - ord(det M)/2 at unit propagator powers.
	   For a facet there is no normal rescaling. *)
	If[scaling =!= None, basePower = Expand[Total[Rest[a]] + First[a] scaling["Dimension"]/2]];
	If[-First[a] == expected,
		Return[point[False,"expected scaling point",<|"type"->"facet","eR"->basePower|>]]];

	leadingValue = Rest[cpdata2] Abs[delta2]^-Rest[a];
	face = FromCoefficientRules[MapAt[Most,Pick[rules,weights,expected],{All,1}],vars];
	alphaTest = tangentSpaceAlphaTest[face,vars,leadingValue];
	extra = Switch[alphaTest["hiddenRegionQ"],
		True,
			data = If[scaling === None, <||>,
				hiddenRegionScaling[face,vars,leadingValue,-First[a]-expected,basePower,
					MapThread[criticalPointM[#1,vars,scaling["RegulatedPoint"],#2]&,
						{scaling["Hessians"][],{cpdata1,cpdata2}}], {delta1,delta2},
					Lookup[alphaTest,"codimension",Automatic]]];
			point[True,"pinch singularity and \[Alpha]-positive",data],
		False, point[False,"non \[Alpha]-positive",<|"type"->"pseudo-hidden","eR"->Missing["NotApplicable"]|>],
		_, point[Indeterminate,"\[Alpha]-positivity undetermined ("<>alphaTest["info"]<>")"]];
	Append[extra,"alphaTest"->alphaTest["info"]]
];


(* In regulated mode "type" and "eR" are aligned with each sector's
   "exponents". eR is the power of |letter| for unit propagator powers.
   "RegulatedPoint" sets the generic critical-point sample independently.
   "Dimension" enters only the reported exponent. *)
Options[analyzeRegions] = {"Diophantine"->True,"Regulated"->True,"RegulatedPoint"->Automatic,
	"Dimension"->4-2 Global`eps};
analyzeRegions[gpol_,vars_,region_,letter_,opts:OptionsPattern[]]:=Module[

	{
		subPointData,critPointSolutionData,regionData,processedData,allhiddenRegionQ,allVerdicts,allReasons,allReason,
		eps,path,terms,regulated=TrueQ[OptionValue["Regulated"]],scaling=None,hessians
	},

	subPointData = findEvaluationPoint[region,letter,"Side"->Automatic,"PrecisionDigits"->20];
	If[subPointData === $Failed, Return[$Failed]];
	critPointSolutionData = solveCriticalPoints[gpol,vars,letter,subPointData,"Diophantine"->OptionValue["Diophantine"],
		"Regulated"->OptionValue["Regulated"],"RegulatedPoint"->OptionValue["RegulatedPoint"]];
	If[critPointSolutionData === $Failed, Return[$Failed]];

	(* Regulated mode has a single full sector. Differentiate once, only
	   if a positive pinch is reached. *)
	If[regulated,
		hessians[] := hessians[] = D[#,{vars,2}]& /@ {First[critPointSolutionData["gpols"]],First[critPointSolutionData["gpols2"]]};
		scaling = <|"Dimension"->OptionValue["Dimension"],"Hessians"->hessians,
			"RegulatedPoint"->critPointSolutionData["RegulatedPoint"]|>
	];
	(* Share exact kinematics, sector supports and decompositions across branches. *)
	path[] := path[] = letterPath[letter,subPointData,critPointSolutionData["kinData2"],eps];
	terms[i_] := terms[i] = sectorTerms[gpol,vars,critPointSolutionData["sectors"][[i]],path[],eps];
	regionData = Block[{$landauComponentCache=<||>}, Monitor[
		Table[
			analyseCriticalPoint[
				critPointSolutionData["critPoints"][[i]][[j]],critPointSolutionData["critPoints2"][[i]][[j]],
				critPointSolutionData["gpols"][[i]],critPointSolutionData["gpols2"][[i]],
				critPointSolutionData["sectors"][[i]],subPointData["delta"],critPointSolutionData["kinData2"]["delta"],terms[i],scaling
			]
		,
			{i,1,critPointSolutionData["critPoints"]//Length},{j,1,critPointSolutionData["critPoints"][[i]]//Length}
		]
	,
		{i,j}
	]];

	processedData = Table[
		<|
			"sector"->critPointSolutionData["sectors"][[i]],
			"hiddenRegionQ"->(regionData[[i]]//Map[#["hiddenRegionQ"]&]),
			"reason"->(regionData[[i]]//Map[#["reason"]&]),
			"exponents"->(regionData[[i]]//Map[#["exponents"]&]),
			If[regulated, "type"->(#["type"]& /@ regionData[[i]]), Nothing],
			If[regulated, "eR"->(#["eR"]& /@ regionData[[i]]), Nothing]
		|>
	,
		{i,1,regionData//Length}
	];

	(*True if any critical point passes; otherwise Indeterminate if any is undecided; otherwise False*)
	allVerdicts = processedData // Map[#["hiddenRegionQ"]&] // Flatten;
	allReasons = processedData // Map[#["reason"]&] // Flatten;
	allhiddenRegionQ = allVerdicts // Which[MemberQ[#,True],True,MemberQ[#,Indeterminate],Indeterminate,True,False]&;

	(* For a negative diagram, report the furthest stage reached by a critical point. *)
	allReason = Which[
		allhiddenRegionQ === True, "pinch singularity and \[Alpha]-positive",
		allhiddenRegionQ === Indeterminate, Pick[allReasons,allVerdicts,Indeterminate] // DeleteDuplicates // StringRiffle[#,"; "]&,
		MemberQ[allReasons,"non \[Alpha]-positive"], "non \[Alpha]-positive",
		MemberQ[allReasons,"expected scaling point"], "expected scaling point",
		(*unregulated, no singular sectors: the letter is not a Landau singularity of any sector, so nothing escapes*)
		critPointSolutionData["sectors"] === {}, "no escaping points",
		True, "no critical points"
	];

	Return[If[regulated,
		<|"hiddenRegionQ"->allhiddenRegionQ, "reason"->allReason, "sectors"->processedData, "kinData"->subPointData,
		  "kinData2"->critPointSolutionData["kinData2"], "RegulatedPoint"->critPointSolutionData["RegulatedPoint"]|>,
		<|"hiddenRegionQ"->allhiddenRegionQ, "reason"->allReason, "sectors"->processedData, "kinData"->subPointData,
		  "kinData2"->critPointSolutionData["kinData2"]|>
	]];
];


(* ::Subsection:: *)
(*Presenting Output*)


(* Show each distinct scaling once. Unregulated exponents are local to a sector. *)
tabulateData[result_Association] := Module[
    {sectors = result["sectors"], title, columns, rows, order, sectorRows, span,
     table, strings, widths, width, center, lines},
    title = "Overall verdict = " <> ToString[result["hiddenRegionQ"], InputForm];
    If[KeyExistsQ[result, "RegulatedPoint"] || AnyTrue[sectors, KeyExistsQ[#, "type"] &],
        columns = {"(a0, a)", "Points", "Type", "eR (nu_i = 1)"};
        order = {"hard", "facet", "hidden (nested)", "hidden (simple)", "pseudo-hidden", "hidden (degenerate)", "unresolved"};
        sectorRows[s_] := MapThread[{#1, #2, If[MissingQ[#3], "-", #3]} &,
            Lookup[s, {"exponents", "type", "eR"}]];
        rows = Tally[Catenate[sectorRows /@ sectors]];
        rows = SortBy[Insert[#1, #2, 2] & @@@ rows, FirstPosition[order, #[[3]]] &],
        columns = {"Sector", "(a0, a)", "Hidden region?"};
        sectorRows[s_] := MapIndexed[
            Prepend[#1, If[#2 === {1}, s["sector"], ""]] &,
            DeleteDuplicates[Transpose[Lookup[s, {"exponents", "hiddenRegionQ"}]]]
        ];
        rows = Catenate[sectorRows /@ sectors]
    ];
    table = If[rows === {}, {{Lookup[result, "reason", "no critical points"]}}, Prepend[rows, columns]];
    If[$Notebooks,
        span = PadRight[{title}, Length[First[table]], SpanFromLeft];
        Print[Grid[Prepend[table, span], Alignment -> Center, Spacings -> {2, .7},
            ItemStyle -> {Automatic, {1 -> Bold, 2 -> Bold}},
            Dividers -> {None, {2 -> True, 3 -> True}}]],
        (* The kernel's text renderer ignores Grid alignment and column spans. *)
        strings = Map[If[StringQ[#], #, ToString[#, InputForm]] &, table, {2}];
        widths = Max /@ Transpose[Map[StringLength, strings, {2}]];
        width = Max[StringLength[title], Total[widths] + 3 (Length[widths] - 1)];
        center[s_, n_] := StringPadRight[StringPadLeft[s, Floor[(n + StringLength[s])/2]], n];
        lines = center[StringRiffle[MapThread[center, {#, widths}], "   "], width] & /@ strings;
        Print[OutputForm[StringRiffle[Join[{center[title, width], StringRepeat["-", width]}, lines], "\n"]]]
    ]
];
