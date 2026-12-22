From HB Require Import structures.
From Stdlib Require Import BinPos BinNat.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import cring_base ncring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

(******************************************************************************)
(* Mixed non-commutative and commutative polynomials                          *)
(******************************************************************************)
Module Mixed.

Section EvalSemiRing.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R) (cvm ncvm : positive -> R).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_ncvm_CtoR : forall i c, GRing.comm (ncvm i) (CtoR c)).
Context (comm_cvm : forall x i, GRing.comm x (cvm i)).

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oneCP := (@CPol.oneP C oneC).
Abbreviation addCP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation evalCP := (@CPol.evalP C R CtoR cvm 1).

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t (CPol.t C)).
Abbreviation addP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Abbreviation mulP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation powPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation evalP := (@NCPol.evalP CPol R evalCP ncvm).

Implicit Types (P Q : Pol).

Let eqbCPeq (P Q : CPol) : eqbCP P Q -> evalCP P = evalCP Q.
Proof. exact: CPol.congr_eval. Qed.

Lemma evalDP P Q : evalP (addP P Q) = evalP P + evalP Q.
Proof. exact/NCPol.evalDP/CPol.evalDP. Qed.

Lemma evalMP P Q : evalP (mulP P Q) = evalP P * evalP Q.
Proof.
apply/NCPol.evalMP => //.
- exact: CPol.evalDP.
- exact: CPol.evalMP.
by move=> x p; apply: CPol.comm_evalP.
Qed.

Lemma evalXPN P n : evalP (powPN P n) = evalP P ^+ N.to_nat n.
Proof.
rewrite NCPol.evalXPN //=.
- exact: CPol.evalDP.
- exact: CPol.evalMP.
by move=> x p; apply: CPol.comm_evalP.
Qed.

End EvalSemiRing.

Section EvalRing.
Context (C : Type) (eqbC : C -> C -> bool) (oppC : C -> C).
Context (R : pzRingType) (CtoR : C -> R) (cvm ncvm : positive -> R).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation oppCP := (@CPol.oppP C oppC).
Abbreviation evalCP := (@CPol.evalP C R CtoR cvm 1).

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t (CPol.t C)).
Abbreviation oppP := (@NCPol.oppP CPol oppCP).
Abbreviation evalP := (@NCPol.evalP CPol R evalCP ncvm).

Lemma evalNP P : evalP (oppP P) = - evalP P.
Proof. exact/NCPol.evalNP/CPol.evalNP. Qed.

End EvalRing.

End Mixed.
