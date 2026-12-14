From Trocq Require Import Trocq.
From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrbool ssrfun choice.
From mathcomp Require Import rings_modules_and_algebras.
From mathcomp Require Import monalg.
From mathcomp Require Import cring_base cring_refinements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import CPol.
Import GRing.Theory.

Section Trocq.

Variable (I : choiceType) (vm : positive -> I) (vm_inv : I -> positive).
Variable (C : Type) (eqbC : C -> C -> bool) (zeroC : C) (oneC : C).
Variable (is_normC : pred C).
Hypothesis is_normC_0 : is_normC zeroC.
Hypothesis is_normC_1 : is_normC oneC.

Hypothesis (addC mulC : C -> C -> C).
Hypothesis is_normC_D : {in is_normC &, forall c c' : C, is_normC (addC c c')}.
Hypothesis is_normC_M : {in is_normC &, forall c c' : C, is_normC (mulC c c')}.

Variable (R : nzSemiRingType) (CtoR : C -> R).
Variable (RtoC : R -> C).
Hypothesis (CtoR_0 : CtoR zeroC = 0).
Hypothesis (CtoR_1 : CtoR oneC = 1).
Hypothesis is_normC_C : (forall x : R, is_normC (RtoC x)).
Hypothesis (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Hypothesis (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Hypothesis vm_invlP : cancel vm_inv vm.
Hypothesis vm_invrP : cancel vm vm_inv.
Hypothesis RtoCK : cancel RtoC CtoR.
Hypothesis CtoRK : (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c).

Hypothesis eqbCcorrect : (forall c c' : C, eqbC c c' -> c = c').
Let eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c'.
Proof. by move=> c c' /eqbCcorrect ->. Qed.
Hypothesis (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

(* To circumvent a Trocq limitation we need to define a constant for the types
   we want to define the refinement relation on.
   Trocq fails because it matches on the types being related expecting a
   syntactically equal structure, which is not true in this case.
   To recover from this we hide these types under a name so that Trocq can
   consider them an "atom".
 *)
Definition Pol := (CPol.t C).
(* If we don't force the type of pol to land in Type, then Trocq errors when
   declaring the refinement relation because it fails to make predArgType
   subtype of Type
    *)
Definition pol : Type := {malg R[{cmonom I}]}.

Definition f : pol -> Pol := (malg_to_CPol vm_inv eqbC zeroC oneC addC mulC RtoC).
Definition g : Pol -> pol := (CPol_to_malg vm CtoR).
Lemma fgK : cancel f g.
Proof. by apply (malg_to_CPolK is_normC_0 is_normC_1). Qed.

Definition splitInj : @SplitInj.type pol Pol.
Proof.
unshelve econstructor.
exact: f.
exact: g.
exact: fgK.
Defined.

(* defines the relation as the graph of malg_to_CPol,
   instead of the graph of CPol_to_malg map as were currently doing.
 *)

Definition RelParam : Hierarchy.Param2b4.Rel Pol pol.
Proof. by apply SplitInj.toParamSym; apply splitInj. Defined.

(* With the relation above we can translate (forall p, p = p) into (forall P, P = P).
   However, we cannot directly (forall p q, p + q = q + p) into the corresponding one in Pol.
   We have proofs the addition preserves the graph of CPol_to_malg, but the relation now is phrased in terms of malg_to_CPol.
   We have this issue for every lemma X_R.
   These lemmas can be recovered with the two lemmas below.
*)

Definition is_norm P := is_norm is_normC eqbC zeroC P.
Lemma gf_can : {in is_norm, cancel g f}.
move=> P PP.
apply (CPol.eqbPcorrect eqbCcorrect).
by apply (CPol_to_malgK is_normC_C is_normC_0 is_normC_1 is_normC_D is_normC_M).
Qed.

Lemma norm_im_f : forall p, is_norm (f p).
Proof.
by apply: (norm_malg_to_CPol vm_inv _ _ _ _ _ eqbCsound).
(* apply: (norm_malg_to_CPol)=> // (*????*). *)
Qed.


Definition RelParamSym : Hierarchy.Param42b.Rel pol Pol.
Proof. apply: Param2b4_sym; apply RelParam. Defined.

Trocq Use Param01_paths.

Definition Rel : Pol -> pol -> Type :=
  fun P p => CPol_R vm is_normC eqbC zeroC CtoR p P.

Lemma RelRelP: forall p P, Rel P p -> RelParam P p.
Proof.
rewrite /sym_rel/Rel/CPol_R -/g.
rewrite /Hierarchy.rel/=/sym_rel/graph.
by move=> p P [<- normP]; rewrite gf_can.
Defined.

Lemma RelRel_inv : forall p P, is_norm P -> RelParam P p -> Rel P p.
Proof.
rewrite /sym_rel/Rel/CPol_R -/g.
rewrite /Hierarchy.rel/=/sym_rel/graph.
move=> p P normP fpP.
by split; rewrite // -fpP fgK.
Defined.

Definition Map : Pol -> pol := (CPol_to_malg vm CtoR).

Definition Rel_in_graph : forall P p, Rel P p -> Map P = p.
Proof. by move=> P p [<-]. Defined.

(* Axiom pol_uip : forall (p q : pol) (e1 e2: p = q), e1 = e2. *)

(* Lemma Rel_irrel : forall P p (r1 r2 : Rel P p), r1 = r2. *)
(* Proof. *)
(*   move=> P p. *)
(*   rewrite /sym_rel/Rel/CPol_R -/g -/(is_norm P). *)
(*   move=> [eq1 normP1] [eq2 normP2]. *)
(*   rewrite (eqtype.bool_irrelevance normP1 normP2). *)
(*   by rewrite (pol_uip eq1 eq2). *)
(* Defined. *)

(* Definition RelParam_w : Hierarchy.Param2b4.Rel Pol pol. *)
Definition RelParam_w : Hierarchy.Param2b3.Rel Pol pol.
Proof.
- eexists.
by econstructor; exact: Rel_in_graph.
rewrite /sym_rel; unshelve econstructor.
- exact: f.
- move=> p P fpP.
  apply RelRel_inv=> //.
  by rewrite -fpP norm_im_f //.
- exact: RelRelP.
(* - rewrite /sym_rel. *)
(*   move=> p P r/=. *)
(*   move: (RelRel_inv _ _)=> r2. *)
(*   apply Rel_irrel. *)
Defined.

(* Definition RelParam_wSym : Hierarchy.Param42b.Rel pol Pol. *)
Definition RelParam_wSym : Hierarchy.Param32b.Rel pol Pol.
Proof. apply: Param2b3_sym; apply RelParam_w. Defined.

Trocq Use RelParam_w.
Trocq Use RelParam_wSym.

(* We can turn arguments of type Pol into arguments of type pol *)
Goal (forall (T : Type), Pol -> T).
Proof.
  trocq.
  suff : forall T, pol -> T by [].
  Abort.

(* We can turn conclusions in pol to conclusions in Pol. *)
Goal (pol).
Proof.
  trocq.
  suff : Pol by [].
  Abort.

(* we cannot turn this goal into forall p, p = p only Pol in normal form can be
   turned into a Pol. *)
  Goal (forall (P : Pol), P = P).
  Proof.
    Fail trocq.
  (* It fails because the type of the goal is a dependent function,
     and for the proof transfer to work one needs the graph of CPol_to_malg to
     be included in CPol_R. That is, we need the refinement relation to be also
     of kind 2a. However, we can only turn polynomials in normal form into pol.
     This type of goal will never work for Pol, but it could for
     P : Pol | is_norm P.
     If the goal[P] was instead goal[normalize P], then we would be able to
     transfer. We could compose with a normalization procedure by default to
     sort this out.
   *)
    Abort.

  (* turns an arbitrary pol into an arbitary Pol *)
  Goal (forall (p : pol), p = p).
  Proof.
  trocq.
  suff : forall p' : Pol, p' = p' by [].
    Abort.

Section operations.

  Definition zeroP : Pol := (CPol.zeroP zeroC).
  Definition zero_pol : pol := 0.
  Definition zero_R_sym : RelParam_wSym zero_pol zeroP := zero_R vm eqbC is_normC_0 CtoR_0.
  Trocq Use zero_R_sym.
  Definition zero_RR : RelParam_w zeroP zero_pol := zero_R vm eqbC is_normC_0 CtoR_0.
  Trocq Use zero_RR.

  Goal zeroP = zeroP.
  Proof.
    trocq.
  suff : zero_pol = zero_pol by [].
    Abort.

  Goal zero_pol = zero_pol.
  Proof.
  trocq.
  suff: zeroP = zeroP by [].
    Abort.

  Definition addPol : Pol -> Pol -> Pol := CPol.addP eqbC zeroC addC.
  Definition addpol : pol -> pol -> pol := fun p q => p + q.

  Lemma add_R : forall P p, RelParam_w P p -> forall Q q, RelParam_w Q q ->
                                                    RelParam_w (addPol P Q) (addpol p q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Definition add_R_sym : forall p P, RelParam_wSym p P -> forall q Q, RelParam_wSym q Q ->
                                                  RelParam_wSym (addpol p q) (addPol P Q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Trocq Use add_R add_R_sym.

  Goal (addpol zero_pol zero_pol) = zero_pol.
  Proof.
    trocq.
    suff: (addPol zeroP zeroP = zeroP) by [].
    Abort.

  Goal (forall P : Pol, addPol P zeroP = P) -> forall (p : pol), addpol p zero_pol = p.
  Proof.
  move=> H.
  trocq.
  exact: H.
  Abort.

  Definition eqbPol : Pol -> Pol -> Type := fun P Q => (CPol.eqbP eqbC P Q).
  Definition eqbpol : pol -> pol -> Type := fun p q => (eqtype.eq_op p q).
  Hypothesis inj_vm : injective vm.

  Definition eqb_R : forall P p, RelParam_w P p ->
                            forall Q q, RelParam_w Q q ->
                                   Hierarchy.Param11.Rel (eqbPol P Q) (eqbpol p q).
                                  (* if one defines the conclusion below instead,
                                    the Trocq fails in elaboration *)
                                   (* Hierarchy.Param11.Rel (eqbpol p q) (eqbPol P Q). *)
  Proof.
  move=> P p /(eqb_R inj_vm is_normC_0 is_normC_1 eqbCsound eqbCcomplete CtoR_0) H Q q.
  move=> /H; rewrite /eqbpol/eqbPol=> ->.
  exact: id_Param11.
  Defined.

  Definition eqb_R_sym : forall p P, RelParam_wSym p P ->
                            forall q Q , RelParam_wSym q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol P Q).
  Proof.
  move=> p P pR q Q qR.
  by apply Param11_sym; apply eqb_R.
  Defined.

  Trocq Use eqb_R.
  Trocq Use eqb_R_sym.

  Goal forall p q, (eqbpol q p).
    Proof.
      trocq.
      suff : forall p' q' : Pol, eqbPol q' p'. by [].
      Abort.

  Goal forall P Q, (eqbPol Q P).
  Proof.
    Fail trocq. (* not every Pol is a pol *)
    Abort.

  Goal (eqbpol zero_pol zero_pol).
    Proof.
      trocq.
      suff: eqbPol zeroP zeroP. by [].
      Abort.

  Goal (eqbPol zeroP zeroP).
      trocq.
      suff: eqbpol zero_pol zero_pol by [].
      Abort.

End operations.
End Trocq.

