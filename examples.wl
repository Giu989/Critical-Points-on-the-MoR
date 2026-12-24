(* ::Package:: *)

(* ::Title:: *)
(*Some Critical Points on the Method of Regions*)


(* ancillary files for Some Critical Points on the Method of Regions *)
(* Kata Benedek, Giulio Crisanti, Franz Herzog, Sven F. Stawinski, Emese Ungar *)


(* ::Section::Closed:: *)
(*Setup*)


(* Load the functions. *)
Get[FileNameJoin[{If[$InputFileName === "", NotebookDirectory[],
    DirectoryName[$InputFileName]], "regions.wl"}]];


(* ::Section::Closed:: *)
(*General Usage*)


(*here we showcase how to use analyzeRegions[] and discuss various options on the one loop massive bubble*)


(* analyzeRegions accepts as input: *)
(* (1) the Lee-Pomeransky G polynomial *)
(* (2) the variables of the G polynomial (Schwinger only) *)
(* (3) the physical domain (kinematic inequalities) for which the Feynman integral is being evaluated *)
(* (4) the singularity being considered (can be implicitly defined) *)
(* Use m1 in the threshold and pseudo-threshold formulas, and m1sq for the small-mass limit. *)
gpol = x1 + x2 + (m1^2 x1 + m2^2 x2) (x1 + x2) - s x1 x2;
vars = {x1, x2};
\[Lambda] = s - (m1 + m2)^2;
kinematicRegion = m1 > 0 && m2 > 0 && s > (m1 + m2)^2;
data = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];


data


(*the first outputs from analyzeRegions is a verdict on whether the Feynman integral contains any hidden regions*)
data["hiddenRegionQ"]
data["reason"]


(*the sectors key provides information on each critical point*)
(*the explicit scaling vector is given, whether it corresponds to a region, and the scaling of the region*)
data["sectors"][[1]]
data["sectors"][[1]]["exponents"]


(* This information can be neatly packaged into a table using tabulateData[]. *)
data // tabulateData


(*Important function options include:*)
analyzeRegions // Options


(* "Dimension" defaults to 4 - 2 eps. "RegulatedPoint" fixes the regulators.
   "Regulated" -> False shows each sector, scaling and hidden-region decision at nu = 0. *)


(*Importantly, "Regulated" -> False switches to computing the critical points with the unregulated equations, which can in difficult cases result in significant performance speedups (see the last example)*)
(*note that the table presentation is different due to the different information obtainable from the unregualted critical points*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Section::Closed:: *)
(*One-loop massive bubble*)


(* ::Subsection::Closed:: *)
(*Small mass limit*)


vars = {x1, x2};
gpol = x1 + x2 + (m1sq x1 + m2^2 x2) (x1 + x2) - s x1 x2;
\[Lambda] = m1sq;
kinematicRegion = m1sq > 0 && m2 > 0 && 0 < s < m2^2;
bubbleSmallMass = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[bubbleSmallMass];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Threshold Limit*)


vars = {x1, x2};
gpol = x1 + x2 + (m1^2 x1 + m2^2 x2) (x1 + x2) - s x1 x2;
\[Lambda] = s - (m1 + m2)^2;
kinematicRegion = m1 > 0 && m2 > 0 && s > (m1 + m2)^2;
bubbleThreshold = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[bubbleThreshold];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Pseudo-threshold Limit*)


(* The line m1 x1 = -m2 x2 misses the positive orthant. *)
vars = {x1, x2};
gpol = x1 + x2 + (m1^2 x1 + m2^2 x2) (x1 + x2) - s x1 x2;
\[Lambda] = s - (m1 - m2)^2;
kinematicRegion = m1 > m2 > 0 && (m1 - m2)^2 < s < (m1 + m2)^2;
bubblePseudoThreshold = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[bubblePseudoThreshold];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Section::Closed:: *)
(*Section 6.1   One-loop triangle*)


(* ::Subsection::Closed:: *)
(*Threshold Limit*)


vars = {x1, x2, x3};
gpol = (1 + m1^2 x1 + m2^2 x2) (x1 + x2 + x3) - s x1 x2;
\[Lambda] = s - (m1 + m2)^2;
kinematicRegion = m1 > 0 && m2 > 0 && s > (m1 + m2)^2;
triangleThreshold = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[triangleThreshold];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Section::Closed:: *)
(*Section 6.2   One-loop pentagons*)


(* ::Subsection::Closed:: *)
(*Section 6.2.1   Small mass limit*)


(* The Glauber hidden region only appears with the regualted equations. *)
(* This is because this integral is reducible, and the basis of master integrals sees this region as facet and not as hidden. *)
vars = {x1, x2, x3, x4, x5};
gpol = (1 + m1sq x1) (x1 + x2 + x3 + x4 + x5) + s (x2 - x3) (x4 - x5);
\[Lambda] = m1sq;
kinematicRegion = s > 0 && m1sq > 0;
pentagonSmallMass = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[pentagonSmallMass];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Section 6.2.2   Soft-collinear limit*)


vars = {x1, x2, x3, x4, x5};
gpol = x1 + x2 + x3 + x4 + x5 + s14 (x2 - ratio x3) x4 +
    s12 (v x1 x4 - x2 x5 + (v - 1) x2 x4 + ratio x3 x5) +
    s12^2 w x3 (x1 + x5);
\[Lambda] = s12;
kinematicRegion = s12 > 0 && s14 > 0 && ratio > 0 && v > 0 && w > 0 &&
    (ratio + v + w s12 (1 - v))^2 < 4 (1 + ratio) s14 w v;
pentagonSoftCollinear = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[pentagonSoftCollinear];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Section::Closed:: *)
(*Section 6.3   The Aquarium (two-loop Fish)*)


(* ::Subsection::Closed:: *)
(*Section 6.3.1   Spacelike-collinear limit*)


vars = {x1, x2, x3, x4, x5, x6};
gpol = (x1 + x2) (x3 + x4 + x5 + x6) + (x3 + x4) (x5 + x6) +
    s ((rho x3 - x4) (x2 x5 + chi x1 x6) + (1 + rho) (1 + chi) x2 x3 x6 +
       c kT (x2 x3 - x1 x4) x6 + 4 kT^2 (x1 x4 - x2 x3) x5);
\[Lambda] = kT;
kinematicRegion = s > 0 && rho > 0 && -1 < chi < 0 && c != 0 && kT > 0 &&
    (rho c + 4 kT (1 + rho - rho chi))^2 <
        -16 chi rho (1 + rho) (1 + chi + c kT + 4 kT^2);
fishSpacelikeCollinear = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[fishSpacelikeCollinear];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Section 6.3.2   Near-planar limit*)


vars = {x1, x2, x3, x4, x5, x6};
gpol = (x1 + x2) (x3 + x4 + x5 + x6) + (x3 + x4) (x5 + x6) +
    P4 (((wRe^2 + wIm^2)/X34 + 1 + X45 ((1 - wRe)^2 + wIm^2)) (X34 x2 x3 x5 + x1 x4 x6) +
        (X34 + 1 + 1/X45) ((wRe^2 + wIm^2) x1 x4 x5/X34 + x2 x3 x6) -
        ((1 + X45 (1 - wRe))^2 + X45^2 wIm^2) x2 x4 x5/X45 -
        ((wRe - X34 X45 (1 - wRe))^2 + (1 + X34 X45)^2 wIm^2) x1 x3 x6/(X34 X45)) // Expand;
\[Lambda] = 2 wIm;
kinematicRegion = X34 > 0 && X45 > 0 && P4 > 0 && wRe < 0 && wIm > 0;
fishNearPlanar = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[fishNearPlanar];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Section 6.3.3   Fixed-transverse multi-Regge and near-planar limit*)


vars = {x1, x2, x3, x4, x5, x6};
\[Lambda] = 2 wIm;
gpol = (x1 + x2) (x3 + x4 + x5 + x6) + (x3 + x4) (x5 + x6) +
    ((a b ((1 - wRe)^2 + wIm^2) + a \[Lambda] + (wRe^2 + wIm^2) \[Lambda]^2) (x2 x3 x5 + \[Lambda] x1 x4 x6/a) +
     (a b + b \[Lambda] + \[Lambda]^2) (\[Lambda] x2 x3 x6/b + (wRe^2 + wIm^2) \[Lambda]^2 x1 x4 x5/(a b)) -
     ((b (1 - wRe) + \[Lambda])^2 + b^2 wIm^2) \[Lambda] x2 x4 x5/b -
     ((a b (1 - wRe) - wRe \[Lambda]^2)^2 + (a b + \[Lambda]^2)^2 wIm^2) x1 x3 x6/(a b)) /
    (a b (1 - wRe)^2) // Expand;
kinematicRegion = a > 0 && b > 0 && wRe < 0 && wIm > 0;
fishMRK = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[fishMRK];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Section 6.3.4   Central-soft limit*)


vars = {x1, x2, x3, x4, x5, x6};
\[Lambda] = p4Plus;
gpol = (x1 + x2) (x3 + x4 + x5 + x6) + (x3 + x4) (x5 + x6) +
    ((a b + a (u^2 + v^2) \[Lambda]^3 + \[Lambda]^4) (x2 x3 x5 + \[Lambda]^3 x1 x4 x6/a) +
     (a b + b \[Lambda]^3 + \[Lambda]^4 ((1 + u \[Lambda])^2 + v^2 \[Lambda]^2))
         ((u^2 + v^2) \[Lambda]^3 x2 x3 x6/b + \[Lambda]^4 x1 x4 x5/(a b)) -
     ((b + u \[Lambda]^2 + (u^2 + v^2) \[Lambda]^3)^2 + v^2 \[Lambda]^4) \[Lambda]^3 x2 x4 x5/b -
     ((a b + \[Lambda]^4 (1 + u \[Lambda]))^2 + v^2 \[Lambda]^10) x1 x3 x6/(a b)) / (a b) // Expand;
kinematicRegion = a > 0 && b > 0 && u != 0 && v > 0 && p4Plus > 0;
fishCentralSoft = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[fishCentralSoft];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Section::Closed:: *)
(*Section 6.4   Three-loop Crowns*)


(* ::Subsection::Closed:: *)
(*Section 6.4.1   Regge limit, Tables 12 and 13*)


(* The Glauber hidden region only appears with the regualted equations. *)
(* This is because this integral is reducible, and the basis of master integrals sees this region as facet and not as hidden. *)
vars = {x1, x2, x3, x4, x5, x6, x7, x8};
gpol = (x1 + x2) (x3 + x4) (x5 + x6 + x7 + x8) + (x1 + x2 + x3 + x4) (x5 + x6) (x7 + x8) -
    s12 (x2 x5 - x1 x6) (x4 x7 - x3 x8) - s13 (x2 x3 - x1 x4) (x6 x7 - x5 x8) // Expand;
\[Lambda] = -s13;
kinematicRegion = s12 > 0 && -s12 < s13 < 0;
crownRegge = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]];
tabulateData[crownRegge];


(*unregulated*)
analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated" -> False] // tabulateData


(* ::Subsection::Closed:: *)
(*Section 6.4.2   Wide-angle limit with one leg off shell, Table 14*)


vars = {x1, x2, x3, x4, x5, x6, x7, x8};
gpol = (x1 + x2) (x3 + x4) (x5 + x6 + x7 + x8) + (x1 + x2 + x3 + x4) (x5 + x6) (x7 + x8) -
    s12 (x2 x5 - x1 x6) (x4 x7 - x3 x8) - s13 (x2 x3 - x1 x4) (x6 x7 - x5 x8) -
    p1sq (x1 x2 ((x3 + x4) (x5 + x6 + x7 + x8) + (x5 + x6) (x7 + x8)) +
        (x2 x3 x5 + x1 x4 x6) (x7 + x8)) // Expand;
\[Lambda] = p1sq;
kinematicRegion = s12 > 0 && -s12 < s13 < 0 && 0 < p1sq < s12 + s13;
crownWideAngle = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda]]; // AbsoluteTiming // First
tabulateData[crownWideAngle];


(*for complicated examples, the unregulated equations result in far simpler polynomial systems to analyse*)
crownWideAngleUnregulated = analyzeRegions[gpol, vars, kinematicRegion, \[Lambda], "Regulated"->False]; // AbsoluteTiming // First
tabulateData[crownWideAngleUnregulated];

