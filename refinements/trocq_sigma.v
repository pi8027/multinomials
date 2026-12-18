From Trocq Require Import Trocq.
From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype choice.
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
Hypothesis (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Let eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c'.
Proof. by move=> c c' /eqbCcorrect ->. Qed.


Definition is_norm P := is_norm is_normC eqbC zeroC P.

Definition Pol := (CPol.t C).
#[projections(primitive)] Record Pol_norm := mkPol {
    Pol_of_Pol_norm :> CPol.t C ;
    normP : is_norm Pol_of_Pol_norm
  }.

Definition pol : Type := {malg R[{cmonom I}]}.

Definition implem : pol -> Pol := (implem vm_inv eqbC zeroC oneC addC mulC RtoC).

Lemma norm_implem : forall p, is_norm (implem p).
Proof.
by apply/norm_implem/CtoR_1.
Qed.

Definition implem' : pol -> Pol_norm := fun p=> mkPol (norm_implem p).
Definition spec : Pol -> pol := (spec vm CtoR).
Definition spec' : Pol_norm -> pol := spec \o Pol_of_Pol_norm.

Lemma fgK : cancel implem spec.
Proof. by apply (implemK is_normC_0 is_normC_1). Qed.

Lemma f'g'K : cancel implem' spec'.
Proof. exact: fgK. Qed.

Lemma Pol_norm_inj : forall (P1 P2 : Pol_norm), (Pol_of_Pol_norm P1) = (Pol_of_Pol_norm P2) -> P1 = P2.
Proof.
move=> []P1 pnorm1 []P2 pnorm2 /= Peq.
case: _  /Peq pnorm2=> pnorm2.
by congr mkPol; apply bool_irrelevance.
Qed.

Lemma gf_can : {in is_norm, cancel spec implem}.
Proof.
by move=> ? ?; apply/(CPol.eqbPcorrect eqbCcorrect)/specK.
Qed.

Lemma g'f'_can : cancel spec' implem'.
Proof.
by move=> []? ?; apply/Pol_norm_inj/gf_can.
Qed.

Definition iso : @Iso.type pol Pol_norm.
Proof.
unshelve econstructor.
exact: implem'.
exact: spec'.
exact: fgK.
exact: g'f'_can.
Defined.

Definition RelParam : Hierarchy.Param44.Rel Pol_norm pol.
Proof. by apply Iso.toParamSym; apply iso. Defined.

(* HB.instance Definition _ *)
(*   (eqbCrefl: reflexive eqbC) := *)
(*   hasDecEq.Build (CPol.t C) (@CPol.t_eqP_aux C eqbC eqbCcorrect eqbCrefl). *)
(* Check Pol : eqType. *)

(* Lemma Pol_uip : forall (p q : Pol) (e1 e2: p = q), e1 = e2. *)
(* by apply eq_irrelevance. *)
(* Qed. *)

Definition RelParamSym : Hierarchy.Param44.Rel pol Pol_norm.
Proof. by apply /Param44_sym/RelParam. Defined.

Definition Rel : Pol_norm -> pol -> Type :=
  fun P p => t_R vm is_normC eqbC zeroC CtoR p P.

Lemma RelRelP: forall p P, Rel P p -> RelParam P p.
Proof.
rewrite /sym_rel/Rel/t_R -/spec.
rewrite /Hierarchy.rel/=/sym_rel/graph.
by move=> p P [<- normP]; rewrite g'f'_can.
Defined.

Lemma RelRel_inv : forall p P,  RelParam P p -> Rel P p.
Proof.
rewrite /sym_rel/Rel/t_R -/spec.
rewrite /Hierarchy.rel/=/sym_rel/graph.
rewrite /implem'.
move=> p []P normP fpP.
by split=> [| //]; rewrite -fpP /implem' /= fgK.
Defined.

Definition Map : Pol -> pol := spec.
Definition Map' : Pol_norm -> pol := Map \o Pol_of_Pol_norm.

Definition graph_in_Rel : forall P p, Map' P = p -> Rel P p.
Proof.
move=> []P PP p.
rewrite /Rel /t_R -/spec -/(is_norm P)=> H.
by split=> //.
Defined.

Definition Rel_in_graph : forall P p, Rel P p -> Map' P = p.
Proof. by move=> P p [<-]. Defined.

Lemma pol_uip : forall (p q : pol) (e1 e2: p = q), e1 = e2.
by apply eq_irrelevance.
Qed.

Lemma Rel_irrel : forall P p (r1 r2 : Rel P p), r1 = r2.
Proof.
move=> P p.
rewrite /sym_rel/Rel/t_R -/spec -/(is_norm P).
move=> [eq1 normP1] [eq2 normP2].
rewrite (bool_irrelevance normP1 normP2).
by rewrite (pol_uip eq1 eq2).
Defined.

Definition RelParam_w : Hierarchy.Param44.Rel Pol_norm pol.
Proof.
eexists.
+ unshelve econstructor.
  - exact: spec'.
  - exact: graph_in_Rel.
  - exact: Rel_in_graph.
  - by move=> p P r; apply/Rel_irrel.
+ unshelve econstructor.
  - exact: implem'.
  - move=> p P fpP.
    by apply RelRel_inv=> //.
  - exact: RelRelP.
  - rewrite /sym_rel.
    move=> p P r/=.
    move: (RelRel_inv _)=> r2.
    apply Rel_irrel.
Defined.

Definition RelParam_w_Sym : Hierarchy.Param44.Rel pol Pol_norm.
Proof.
apply Param44_sym; apply RelParam_w.
Defined.

(* TODO Tomas: generalize this scheme *)
Definition graph_of_coercion : Pol_norm -> Pol -> Type :=
  (fun P Q => (Pol_of_Pol_norm P = Q) * is_norm Q)%type.

Definition m := Pol_of_Pol_norm.
Lemma mR (a : Pol_norm) (b : Pol) (eq : m a = b) : graph_of_coercion a b.
Proof.
split; first by exact: eq.
by apply: (transport is_norm eq); apply /normP.
Defined.

Definition Rm (a : Pol_norm) (b : Pol) (r : graph_of_coercion a b) : m a = b :=
  (transport _ r.1 erefl).

Definition mRRmK (a : Pol_norm) (b : Pol) (r : graph_of_coercion a b) :
           mR (Rm r) = r.
Proof.
rewrite /Rm.
case: r=> eq b_norm/=; congr pair; last by apply eq_irrelevance.
by case: _ / eq.
Defined.

Lemma com : Pol -> Pol_norm.
Proof.
move=> P.
case: (boolP (is_norm P))=> [normP|normPN].
- exact: (mkPol normP).
- by apply (mkPol (norm0P eqbC is_normC_0)).
Defined.

Lemma Rcom (a : Pol) (b : Pol_norm) (r : sym_rel graph_of_coercion a b): com a = b.
Proof.
rewrite /com; case: r=> eq.
case: _ / eq=> b_norm.
refine (match boolP (is_norm b) with AltTrue b => _ | AltFalse b => _ end).
- by apply Pol_norm_inj.
- by rewrite b_norm in b.
Defined.

Definition RelPolW : Hierarchy.Param42b.Rel Pol_norm Pol.
Proof.
unshelve econstructor.
exact: graph_of_coercion.
apply (Map4.BuildHas m mR Rm mRRmK).
apply: (Map2b.BuildHas _ _ _ com Rcom).
Defined.

Definition RelPolW_Sym : Hierarchy.Param2b4.Rel Pol Pol_norm.
Proof. by apply: Param42b_sym; apply RelPolW. Defined.

Definition RelParam_wW : Hierarchy.Param42b.Rel pol Pol.
Proof. by apply (Param42b_trans RelParam_w_Sym RelPolW). Defined.

Definition RelParam_wW_Sym : Hierarchy.Param2b4.Rel Pol pol.
Proof. by apply Param42b_sym; apply RelParam_wW. Defined.

Definition RelParam_wW_SymSym : Hierarchy.Param42b.Rel pol Pol.
Proof. by apply Param2b4_sym; apply RelParam_wW_Sym. Qed.

Section operations.

  Definition zeroP' : Pol := (CPol.zeroP zeroC).

  Lemma zeroP : Pol_norm.
  Proof. apply: (@mkPol zeroP' _). by rewrite /zeroP'. Defined.

  Definition zero_pol : pol := 0.
  Definition zero_R_sym : RelParam_w_Sym zero_pol zeroP := zero_R vm eqbC is_normC_0 CtoR_0.
  Definition zero_RR : RelParam_w zeroP zero_pol := zero_R vm eqbC is_normC_0 CtoR_0.

  Definition zero_RR_w : RelParam_wW_Sym zeroP' zero_pol.
  Proof. by eexists; split; first exact: zero_R_sym. Defined.

  Definition zero_R_w_Sym : RelParam_wW zero_pol zeroP'.
  Proof. by eexists; split; first exact: zero_R_sym. Defined.

  Definition addPol' : Pol -> Pol -> Pol := CPol.addP eqbC zeroC addC.
  Lemma addPol : Pol_norm -> Pol_norm -> Pol_norm.
    refine (fun P Q=> _).
    unshelve econstructor.
    exact: (addPol' P Q).
    apply/normDP=> //.
    apply (normP P).
    apply (normP Q).
  Defined.
  Definition addpol : pol -> pol -> pol := fun p q => p + q.

  Lemma add_R : forall P p, RelParam_w P p -> forall Q q, RelParam_w Q q ->
                                                    RelParam_w (addPol P Q) (addpol p q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Definition add_R_sym : forall p P, RelParam_w_Sym p P -> forall q Q, RelParam_w_Sym q Q ->
                                                  RelParam_w_Sym (addpol p q) (addPol P Q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Lemma add_R_w_Sym : forall P p, RelParam_wW_Sym P p -> forall Q q, RelParam_wW_Sym Q q ->
                                                    RelParam_wW_Sym (addPol' P Q) (addpol p q).
  Proof. move=> P p r Q q qR.
  case: r=> P_norm []pP_normR []<- norm_Pnorm.
  case: qR=> Q_norm []qQ_normR []<- norm_Qnorm.
  eexists; split; first by apply: (add_R_sym pP_normR qQ_normR).
  by split=> //; apply normDP=> //.
  Defined.

  Lemma add_R_w : forall p P, RelParam_wW p P -> forall q Q, RelParam_wW q Q ->
                                                      RelParam_wW (addpol p q) (addPol' P Q).
  Proof. move=> p P pR q Q qR. by apply add_R_w_Sym. Defined.


  Definition eqbPol' : Pol -> Pol -> Type := fun P Q => (CPol.eqbP eqbC P Q).
  Definition eqbPol : Pol_norm -> Pol_norm -> Type := eqbPol'.
  Definition eqbpol : pol -> pol -> Type := fun p q => (p == q).
  Hypothesis inj_vm : injective vm.

  Definition eqb_R : forall P p, RelParam_w P p ->
                            forall Q q, RelParam_w Q q ->
                                   Hierarchy.Param11.Rel (eqbPol P Q) (eqbpol p q).
  Proof.
  move=> P p /(eqb_R inj_vm is_normC_0 is_normC_1 eqbCsound eqbCcomplete CtoR_0) H Q q.
  move=> /H; rewrite /eqbpol/eqbPol=> ->.
  exact: id_Param11.
  Defined.

  Definition eqb_R_sym : forall p P, RelParam_w_Sym p P ->
                            forall q Q , RelParam_w_Sym q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol P Q).
  Proof.
  move=> p P pR q Q qR.
  by apply Param11_sym; apply eqb_R.
  Defined.

  Definition eqb_R_w : forall (p : pol) P, RelParam_wW p P ->
                            forall q (Q : Pol), RelParam_wW q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol' P Q).
  Proof. move=> p P r q Q qR.
  case: r=> P_norm []pP_normR []<- norm_Pnorm.
  case: qR=> Q_norm []qQ_normR []<- norm_Qnorm.
  by apply eqb_R_sym.
  Defined.

  Definition eqb_R_w_Sym : forall  P (p : pol), RelParam_wW_Sym P p ->
                            forall (Q : Pol) q, RelParam_wW_Sym Q q ->
                                   Hierarchy.Param11.Rel (eqbPol' P Q) (eqbpol p q).
  Proof. by move=> P p r Q q qR; apply Param11_sym; apply eqb_R_w. Qed.


  Trocq Use RelParam_w.
  Trocq Use RelParam_w_Sym.
  (* circunventing weakening *)
  Definition weird' : Hierarchy.Param01.Rel pol Pol := RelParam_wW.
  Definition weird'' : Hierarchy.Param2a0.Rel pol Pol := RelParam_wW.
  Definition weird''' : Hierarchy.Param02b.Rel pol Pol := RelParam_wW.
  Trocq Use RelParam_wW weird'.
  Trocq Use weird''.
  Trocq Use weird'''.
  Trocq Use RelParam_wW_Sym.
  Trocq Use zero_R_sym.
  Trocq Use zero_RR.
  Trocq Use zero_RR_w zero_R_w_Sym.
  Trocq Use add_R add_R_sym.
  Trocq Use add_R_w add_R_w_Sym.
  Trocq Use eqb_R.
  Trocq Use eqb_R_sym.
  Trocq Use eqb_R_w.
  Trocq Use eqb_R_w_Sym.

Section Pol_norm_and_pol.
Goal (forall (T : Type), Pol_norm -> T).
Proof.
  trocq.
  suff : forall T, pol -> T by [].
  Abort.

Goal (pol).
Proof.
  trocq.
  suff : Pol_norm by [].
  Abort.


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

(* we cannot turn this goal into forall p, p = p only Pol in normal form can be
   turned into a Pol. *)
  Goal (forall (P : Pol_norm) (p : pol), P = P -> p = p).
  Proof.
    trocq.
    Abort.

  Goal (forall (P : Pol_norm), P = P).
  Proof.
    trocq.
    suff : forall P' : pol, P' = P'. by [].
    Abort.

  (* turns an arbitrary pol into an arbitary Pol *)
  Goal (forall (p : pol), p = p).
  Proof.
  trocq.
  suff : forall p' : Pol_norm, p' = p' by [].
    Abort.

  Goal (addpol zero_pol zero_pol) = zero_pol.
  Proof.
    trocq.
    suff: (addPol zeroP zeroP = zeroP) by [].
    Abort.

  Goal (forall P : Pol_norm, addPol P zeroP = P) -> forall (p : pol), addpol p zero_pol = p.
  Proof.
  move=> H.
  trocq.
  exact: H.
  Abort.


  Goal forall p q, (eqbpol q p).
    Proof.
      trocq.
      move.
      suff : forall p' q' : Pol_norm, eqbPol' q' p'. by [].
      Abort.

  Goal forall P Q, (eqbPol Q P).
  Proof.
    (* NEW *)
    trocq.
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

    End Pol_norm_and_pol.
    Section Pol_and_pol.

    Goal (forall (T : Type), Pol -> T).
    Proof.
    trocq.
    suff : forall T, pol -> T by [].
    Abort.

    (* We can turn conclusions in pol to conclusions in Pol. *)
    Goal (pol).
    Proof.
    trocq to Pol.
    suff : Pol by [].
    Abort.

    (* we cannot turn this goal into forall p, p = p only Pol in normal form can be
    turned into a Pol. *)
    Goal (forall (P : Pol), P = P).
    Proof.
        Fail trocq.
        Abort.

    (* turns an arbitrary pol into an arbitary Pol *)
    Goal ( (forall (P Q: Pol), P = Q) -> forall (p q : pol), p = q).
    Proof.
    move=> H.
    trocq to (forall (P Q : Pol), P = Q).
    exact: H.
    Qed.

    Goal (zero_pol = zero_pol) -> zeroP' = zeroP'.
    Proof.
    move=> H.
    trocq to (eq zero_pol zero_pol).
    exact: H.
    Qed.

    Goal (zeroP' = zeroP') -> zero_pol = zero_pol.
    Proof.
    move=> H.
    trocq to (zeroP' = zeroP').
    exact: H.
    Qed.

    Goal (addPol' zeroP' zeroP') = zeroP' -> (addpol zero_pol zero_pol) = zero_pol.
    Proof.
    move=> H.
    trocq to (addPol' zeroP' zeroP' = zeroP').
    exact: H.
    Qed.

    Goal (forall P : Pol, addPol' P zeroP' = P) -> forall (p : pol), addpol p zero_pol = p.
    Proof.
    move=> H.
    trocq to (forall P : Pol, addPol' P zeroP' = P).
    exact: H.
    Qed.

    Goal (forall p' q' : Pol, eqbPol' q' p') -> forall p q, (eqbpol q p).
    Proof.
    move=> H.
    trocq.
    exact: H.
    Qed.

    Goal forall P Q, (eqbPol' Q P).
    Proof.
    Fail trocq. (* not every Pol is a pol *)
    Abort.

    Goal (eqbPol' zeroP' zeroP') -> (eqbpol zero_pol zero_pol).
    Proof.
    move=> H.
    trocq.
    exact: H.
    Qed.

    Goal (eqbpol zero_pol zero_pol) -> (eqbPol' zeroP' zeroP').
    Proof.
    move=> H.
    trocq to (eqbpol zero_pol zero_pol).
    exact: H.
    Qed.
    End Pol_and_pol.

End operations.
End Trocq.
Section TrocqExample.
End TrocqExample.
