From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras ssrint.

(******************************************************************************)
(* This file reimplements the idea of the "almost-ring" structure (Grégoire   *)
(* and Mahboubi 2005) and also extends it to almost Z-module, almost          *)
(* R-module, and almost R-algebra.                                            *)
(* For the "semi" part of the structure, we use the N-module (nmodType),      *)
(* semiring (semiRingType), left R-semimodule (lSemiModType), and left        *)
(* R-semialgebra (lSemiAlgType) structures from MathComp. The "almost"        *)
(* structures are defined as structures on the psoude-opposite operators.     *)
(* For any "semi" structure, the identity function is a pseudo-opposite       *)
(* operator. For any Z-module, ring, R-module, or R-algebra, its opposite     *)
(* operator is a pseudo-opposite operator.                                    *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

HB.mixin Record isNmoduleOpp (U : nmodType) (opp : U -> U) := {
  oppr0' : opp 0 = 0;
  opprD' : forall x y, opp (x + y) = opp x + opp y;
}.

#[short(type="nmodOpp")]
HB.structure Definition NmoduleOpp (U : nmodType) :=
  { opp of @isNmoduleOpp U opp }.

HB.mixin Record NmoduleOpp_isSemiRingOpp
    (R : pzSemiRingType) (opp : R -> R) := {
  mulNr' : forall x y, opp x * y = opp (x * y);
  mulrN' : forall x y, x * opp y = opp (x * y);
}.

#[short(type="semiRingOpp")]
HB.structure Definition SemiRingOpp (R : pzSemiRingType) :=
  { opp of @NmoduleOpp R opp & @NmoduleOpp_isSemiRingOpp R opp }.

HB.mixin Record NmoduleOpp_isLSemiModuleOpp
    (R : pzSemiRingType) (oppR : R -> R)
    (U : lSemiModType R) (oppU : U -> U) := {
  scaleNr' : forall a v, oppR a *: v = oppU (a *: v);
  scalerN' : forall a v, a *: oppU v = oppU (a *: v);
}.

#[short(type="lSemiModOpp")]
HB.structure Definition LSemiModuleOpp
    (R : pzSemiRingType) (oppR : R -> R) (U : lSemiModType R) :=
  { oppU of @NmoduleOpp U oppU & @NmoduleOpp_isLSemiModuleOpp R oppR U oppU }.

#[short(type="lSemiAlgOpp")]
HB.structure Definition LSemiAlgebraOpp
    (R : pzSemiRingType) (oppR : R -> R) (A : pzLSemiAlgType R) :=
  { oppA of @SemiRingOpp A oppA & @NmoduleOpp_isLSemiModuleOpp R oppR A oppA }.

HB.instance Definition _ (U : nmodType) :=
  isNmoduleOpp.Build U idfun erefl (fun _ _ => erefl).
HB.instance Definition _ (U : zmodType) :=
  isNmoduleOpp.Build U -%R (@oppr0 U) (@opprD U).

HB.instance Definition _ (R : pzSemiRingType) :=
  NmoduleOpp_isSemiRingOpp.Build R idfun (fun _ _ => erefl) (fun _ _ => erefl).
HB.instance Definition _ (R : pzRingType) :=
  NmoduleOpp_isSemiRingOpp.Build R -%R (@mulNr R) (@mulrN R).

HB.instance Definition _ (R : pzSemiRingType) (U : lSemiModType R) :=
  @NmoduleOpp_isLSemiModuleOpp.Build R idfun U idfun
    (fun _ _ => erefl) (fun _ _ => erefl).
HB.instance Definition _ (R : pzRingType) (U : lmodType R) :=
  @NmoduleOpp_isLSemiModuleOpp.Build R -%R U -%R (@scaleNr R U) (@scalerN R U).

HB.instance Definition _ (R : pzSemiRingType) (A : pzLSemiAlgType R) :=
  LSemiModuleOpp.on (@idfun A).
HB.instance Definition _ (R : pzRingType) (A : pzLalgType R) :=
  LSemiModuleOpp.on (@GRing.opp A).
