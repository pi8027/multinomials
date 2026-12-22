From HB Require Import structures.
From Stdlib Require Import BinPos BinNat.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import monalg.
From mathcomp Require Import cring_base cring_refinements.
From mathcomp Require Import ncring_base ncring_refinements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

(*********************************************************************)
(* Refinements for mixed non-commutative and commutative polynomials *)
(*********************************************************************)
Module Mixed.

(* Refinements *)
Section RefinementsSemiRing.
Context (cI : choiceType) (cvm : positive -> cI).
Context (ncI : choiceType) (ncvm : positive -> ncI).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R).

Context (cvm_inj : injective cvm).
Context (ncvm_inj : injective ncvm).

Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oneCP := (@CPol.oneP C oneC).
Abbreviation addCP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation is_normCP := (@CPol.is_norm C is_normC eqbC zeroC).
Abbreviation specCP := (@CPol.spec cI cvm C R CtoR).

Let norm0CP := CPol.norm0P eqbC is_normC_0.
Let norm1CP := CPol.norm1P eqbC zeroC is_normC_1.
Let normDCP : {in is_normCP &, forall P Q, is_normCP (addCP P Q)} :=
  CPol.normDP is_normC_0 is_normC_D.
Let normMCP : {in is_normCP &, forall P Q, is_normCP (mulCP P Q)} :=
  CPol.normMP oneC is_normC_0 is_normC_D is_normC_M.
Let eqbCPsound P Q : eqbCP P Q -> specCP P = specCP Q.
Proof. by apply: CPol.congr_eval => /= c c' /eqbCsound->. Qed.
Let eqbCPcomplete : forall P, is_normCP P -> forall Q, is_normCP Q ->
  specCP P = specCP Q -> eqbCP P Q.
Proof.
move=> P normP Q normQ /eqP; congr is_true.
exact: (CPol.eqb_R cvm_inj is_normC_0 is_normC_1 eqbCsound eqbCcomplete).
Qed.
Let specCP_0 : specCP zeroCP = 0.
Proof. by apply/CPol.eval0P; rewrite /= CtoR_0 rmorph0. Qed.
Let specCP_1 : specCP oneCP = 1.
Proof. by apply/CPol.eval1P; rewrite /= CtoR_1 rmorph1. Qed.
Let specCP_D : {morph specCP : p q / addCP p q >-> p + q}.
Proof. exact/CPol.spec_D. Qed.
Let specCP_M : {morph specCP : p q / mulCP p q >-> p * q}.
Proof. exact/CPol.spec_M. Qed.

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t (CPol.t C)).
Abbreviation eqbP := (@NCPol.eqbP CPol eqbCP).
Abbreviation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Abbreviation mkCXi := (fun i => @NCPol.Pc CPol (@CPol.mkXi C zeroC oneC i)).
Abbreviation mkNCXi := (@NCPol.mkXi CPol zeroCP oneCP).
Abbreviation zeroP := (@NCPol.zeroP CPol zeroCP).
Abbreviation oneP := (@NCPol.oneP CPol oneCP).
Abbreviation addP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Abbreviation mulP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation powPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation is_norm := (@NCPol.is_norm CPol is_normCP eqbCP zeroCP).

Lemma eqbCE : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

(* The specification function *)
Definition spec (P : Pol) : {malg R[fmonom ncI * cmonom cI]} :=
  muncurry (NCPol.spec ncvm specCP P).

Definition t_R (p : {malg R[fmonom ncI * cmonom cI]}) (P : Pol) : Type :=
  (spec P = p) * is_norm P.

Lemma eqb_R : forall p P, t_R p P -> forall p' P', t_R p' P' ->
  (p == p') = (eqbP P P').
Proof.
move=> _ P [<- normP] _ Q [<- normQ].
rewrite inj_eq; first exact: (can_inj muncurryK).
exact: (NCPol.eqb_R ncvm_inj norm0CP norm1CP eqbCPsound eqbCPcomplete).
Qed.

Lemma const_R c : is_normC c -> t_R (CtoR c)%:MP (Pc c).
Proof.
move=> norm_c; split => //; apply/malgP; case=> m1 m2.
by rewrite muncurryE/= !mcoeffU raddfMn/= mcoeffU -mulrnA mulnb andbC.
Qed.

Lemma zero_R : t_R 0 zeroP.
Proof.
by split; rewrite // /spec /NCPol.spec NCPol.eval0P//= ?specCP_0 rmorph0.
Qed.

Lemma one_R : t_R 1 oneP.
Proof.
by split; rewrite // /spec /NCPol.spec NCPol.eval1P//= ?specCP_1 rmorph1.
Qed.

Lemma spec_D : {morph spec : p q / addP p q >-> p + q}.
Proof. by move=> ? ?; rewrite /spec NCPol.spec_D// rmorphD. Qed.

Lemma add_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p + q) (addP P Q).
Proof.
by move=> _ P [<- ?] _ Q [<- ?]; split; [exact/spec_D | exact/NCPol.normDP].
Qed.

Lemma spec_M : {morph spec : p q / mulP p q >-> p * q}.
Proof. by move=> ? ?; rewrite /spec NCPol.spec_M// rmorphM. Qed.

Lemma mul_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p * q) (mulP P Q).
Proof.
by move=> _ P [<- ?] _ Q [<- ?]; split; [exact/spec_M | exact/NCPol.normMP].
Qed.

Lemma spec_Xn P n : spec (powPN P n) = spec P ^+ N.to_nat n.
Proof. by rewrite /spec NCPol.spec_Xn// rmorphXn. Qed.

Lemma powN_R : forall p P, t_R p P -> forall n n', N.to_nat n' = n ->
  t_R (p ^+ n) (powPN P n').
Proof.
by move=> _ P [<- ?] _ n <-; split; [exact/spec_Xn | exact/NCPol.normXPN].
Qed.

End RefinementsSemiRing.

Section RefinementsNzSemiRing.
Context (cI : choiceType) (cvm : positive -> cI) (cvm_inv : cI -> positive).
Context (ncI : choiceType).
Context (ncvm : positive -> ncI) (ncvm_inv : ncI -> positive).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : nzSemiRingType) (CtoR : C -> R) (RtoC : R -> C).

Context (is_normC_C : forall x, is_normC (RtoC x)).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oneCP := (@CPol.oneP C oneC).
Abbreviation addCP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation is_normCP := (@CPol.is_norm C is_normC eqbC zeroC).
Abbreviation specCP := (@CPol.spec cI cvm C R CtoR).

Let norm0CP := CPol.norm0P eqbC is_normC_0.
Let norm1CP := CPol.norm1P eqbC zeroC is_normC_1.
Let normDCP : {in is_normCP &, forall P Q, is_normCP (addCP P Q)} :=
  CPol.normDP is_normC_0 is_normC_D.
Let normMCP : {in is_normCP &, forall P Q, is_normCP (mulCP P Q)} :=
  CPol.normMP oneC is_normC_0 is_normC_D is_normC_M.
Let eqbCPsound P Q : eqbCP P Q -> specCP P = specCP Q.
Proof. by apply: CPol.congr_eval => /= c c' /eqbCsound->. Qed.
Let specCP_0 : specCP zeroCP = 0.
Proof. by apply/CPol.eval0P; rewrite /= CtoR_0 rmorph0. Qed.
Let specCP_1 : specCP oneCP = 1.
Proof. by apply/CPol.eval1P; rewrite /= CtoR_1 rmorph1. Qed.
Let specCP_D : {morph specCP : p q / addCP p q >-> p + q}.
Proof. exact/CPol.spec_D. Qed.
Let specCP_M : {morph specCP : p q / mulCP p q >-> p * q}.
Proof. exact/CPol.spec_M. Qed.

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t (CPol.t C)).
Abbreviation eqbP := (@NCPol.eqbP CPol eqbCP).
Abbreviation mkCXi := (fun i => @NCPol.Pc CPol (@CPol.mkXi C zeroC oneC i)).
Abbreviation mkNCXi := (@NCPol.mkXi CPol zeroCP oneCP).
Abbreviation is_norm := (@NCPol.is_norm CPol is_normCP eqbCP zeroCP).

Abbreviation spec := (@spec cI cvm ncI ncvm C R CtoR).
Abbreviation t_R := (@t_R cI cvm ncI ncvm C is_normC eqbC zeroC R CtoR).

Let oneCneq0 : ~~ eqbC oneC zeroC.
Proof.
apply/negP => /eqbCsound; rewrite CtoR_0 CtoR_1.
by apply/eqP; rewrite oner_neq0.
Qed.

Let eqb_R (cvm_inj : injective cvm) (ncvm_inj : injective ncvm) :=
  eqb_R cvm_inj ncvm_inj is_normC_0 is_normC_1 eqbCsound eqbCcomplete CtoR_0.

(* Here we need to assume the coefficient semiring C/R to be non-trivial.     *)
(* We might be able to remove this assumption by redefining [mkXi] (using     *)
(* [mkPinjX]), but we probably don't want C/R to be a trivial ring anyway.    *)
Lemma ncvar_R i : t_R << (ufm (ncvm i), onem) >> (mkNCXi i).
Proof.
split; last exact/NCPol.is_normW/NCPol.norm_mkXi.
rewrite /Mixed.spec [NCPol.spec _ _ _]NCPol.eval_mkXi//=.
- by rewrite specCP_0 rmorph0.
- by rewrite specCP_1 rmorph1.
apply/malgP; case=> m1 m2.
by rewrite muncurryE/= !mcoeffU raddfMn/= mcoeffU/= -mulrnA mulnb andbC.
Qed.

Lemma cvar_R i : t_R << (onem, ucm (cvm i)) >> (mkCXi i).
Proof.
split; last by rewrite /is_norm/= oneCneq0 is_normC_0 is_normC_1.
rewrite /Mixed.spec /NCPol.spec /NCPol.evalP/=.
rewrite [CPol.spec _ _ _]CPol.eval_mkXi//=; apply/malgP; case=> m1 m2.
rewrite muncurryE/= !mcoeffU raddfMn/= mcoeffU/= -mulrnA mulnb andbC.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

(* The implementation function *)
Definition implem (p : {malg R[fmonom ncI * cmonom cI]}) : Pol :=
  NCPol.implem ncvm_inv eqbCP zeroCP oneCP addCP mulCP
    (CPol.implem cvm_inv eqbC zeroC oneC addC mulC RtoC) (mcurry p).

Lemma norm_implem p : is_norm (implem p).
Proof.
rewrite /implem; apply/NCPol.norm_implem/specCP_1/specCP_0 => //= p'.
exact/CPol.norm_implem/CtoR_1/CtoR_0.
Qed.

Lemma implemK :
  cancel ncvm_inv ncvm -> cancel cvm_inv cvm -> cancel RtoC CtoR ->
  cancel implem spec.
Proof.
move=> ncvm_invK cvm_invK RtoCK p.
rewrite /spec /implem (NCPol.implemK norm0CP) //; last exact: mcurryK.
exact: (CPol.implemK is_normC_0 is_normC_1 eqbCsound).
Qed.

Lemma specK :
  cancel ncvm_inv ncvm -> cancel cvm_inv cvm -> cancel RtoC CtoR ->
  cancel ncvm ncvm_inv -> cancel cvm cvm_inv ->
  (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c) ->
  forall P, is_norm P -> eqbP (implem (spec P)) P.
Proof.
move=> ncvm_invK cvm_invK RtoCK ncvmK cvmK CtoRK P HP.
have cvm_inj := can_inj cvmK.
have ncvm_inj := can_inj ncvmK.
suff Hl : t_R (spec P) (implem (spec P)).
  by rewrite -(eqb_R cvm_inj ncvm_inj Hl (erefl, HP)).
by split; [rewrite implemK | exact: norm_implem].
Qed.

End RefinementsNzSemiRing.

Section RefinementsRing.
Context (cI : choiceType) (cvm : positive -> cI).
Context (ncI : choiceType) (ncvm : positive -> ncI).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC : C) (oppC : C -> C).
Context (R : pzRingType) (CtoR : C -> R).

Context (is_normC_0 : is_normC zeroC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).

Let eqbCE := eqbCE eqbCsound eqbCcomplete.

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oppCP := (@CPol.oppP C oppC).
Abbreviation is_normCP := (@CPol.is_norm C is_normC eqbC zeroC).
Abbreviation specCP := (@CPol.spec cI cvm C R CtoR).

Let normNCP : {in is_normCP, forall P, is_normCP (oppCP P)}.
Proof.
apply/CPol.normNP/is_normC_N => c ?.
by rewrite -!eqbCE// ?is_normC_N// CtoR_N CtoR_0 oppr_eq0.
Qed.

Let specCP_N : {morph specCP : p / oppCP p >-> - p}.
Proof. exact/CPol.spec_N. Qed.

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t (CPol.t C)).
Abbreviation eqbP := (@NCPol.eqbP CPol eqbCP).
Abbreviation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Abbreviation oppP := (@NCPol.oppP CPol oppCP).
Abbreviation is_norm := (@NCPol.is_norm CPol is_normCP eqbCP zeroCP).

Abbreviation spec := (@spec cI cvm ncI ncvm C R CtoR).
Abbreviation t_R := (@t_R cI cvm ncI ncvm C is_normC eqbC zeroC R CtoR).

Lemma spec_N : {morph spec : p / oppP p >-> - p}.
Proof. by move=> ?; rewrite /spec NCPol.spec_N// raddfN. Qed.

Lemma opp_R : forall p P, t_R p P -> t_R (- p) (oppP P).
Proof.
move=> _ P [<- normP]; split; first exact: spec_N.
apply/NCPol.normNP/normP/normNCP; case=> //= c ?.
by rewrite -!eqbCE// ?is_normC_N// CtoR_N CtoR_0 oppr_eq0.
Qed.

End RefinementsRing.

End Mixed.
