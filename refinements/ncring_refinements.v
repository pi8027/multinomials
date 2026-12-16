From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.
From mathcomp Require Import zify.
From mathcomp Require Import BinInt_ext ncring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

Local Arguments Pos.add : simpl never.

(************************************************************)
(* Refinements for multivariate non-commutative polynomials *)
(************************************************************)
Module NCPol.
Import NCPol.

Local Arguments NCPol.evalP : clear simpl.

(* The normal form condition of NCPol.t *)
Section NormalForm.
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Notation t := (t C).
Notation eqbP := (eqbP eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation mkPX := (@mkPX C eqbC zeroC).
Notation oppP := (@oppP C oppC).
Notation addCP := (@addCP C addC).
Notation addPX := (@addPX C eqbC zeroC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulCP_aux := (@mulCP_aux C eqbC zeroC mulC).
Notation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).

Implicit Types (P Q : t).

(* [is_norm_aux i P] returns [true] if [P] is not left-divisible by [X_i].    *)
Definition is_norm_aux (i : positive) P : bool :=
  match P with
  | Pc c => ~~ eqbC c zeroC
  | PX j _ _ (Pc c) => ~~ (Pos.eqb i j && eqbC c zeroC)
  | _ => true
  end.

Fixpoint is_norm_rec (b :positive) P : bool :=
  match P with
  | Pc c => is_normC c
  | PX i n P Q =>
    [&& Pos.leb b i, is_norm_aux i P,
      is_norm_rec 1 P & is_norm_rec (Pos.succ i) Q]
  end.

Definition is_norm : t -> bool := is_norm_rec 1.

Lemma is_norm_recW b b' P : Pos.leb b' b -> is_norm_rec b P -> is_norm_rec b' P.
Proof. case: P => //= i n P Q leb /and4P[+ -> -> ->]/=; lia. Qed.

Lemma is_normW b P : is_norm_rec b P -> is_norm P.
Proof. exact/is_norm_recW/Pos_leb_1_l. Qed.

Context (oneCneq0 : ~~ eqbC oneC zeroC).
Context (opp_eq0 : forall c, is_normC c -> eqbC (oppC c) zeroC = eqbC c zeroC).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Lemma norm_mkXi i : is_norm_rec i (mkXi i).
Proof. by rewrite /is_norm/= Pos.leb_refl oneCneq0 is_normC_1 is_normC_0. Qed.

Lemma norm_mkPX i n P Q :
  is_norm P -> is_norm_rec (Pos.succ i) Q -> is_norm_rec i (mkPX i n P Q).
Proof.
rewrite /is_norm; case: P => [c/=|j m Pl Pr/= /and4P[_]].
  by case: ifP => [_ _|/= -> /= -> ->]; first apply: is_norm_recW; lia.
case: ifPn => /=[/andP[/Pos.eqb_spec<- _] -> -> + ->|+ -> -> -> ->].
  by rewrite Pos.leb_refl.
by rewrite Pos.leb_refl/= Pos_leb_1_l !andbT; case: Pr.
Qed.

Lemma norm_oppP P : is_norm P -> is_norm (oppP P).
Proof.
rewrite /is_norm; elim: P xH => [c _ /is_normC_N|]//=.
move=> i j P IHP Q IHQ b /and4P[-> + HP {b j Q}/IHQ->]; rewrite {}IHP//= andbT.
by case: P HP => /=[c /opp_eq0->|j m Pl [c/= /and4P[_ _ _ /opp_eq0->]|]].
Qed.

Lemma norm_addCP b c P :
  is_normC c -> is_norm_rec b P -> is_norm_rec b (addCP c P).
Proof.
elim: P b => [c'|i n P _ Q IHQ] b/=; first exact: is_normC_D.
by move=> + /and4P[-> -> ->/=]; apply: IHQ.
Qed.

Lemma norm_addPX b P i n Q :
  Pos.leb b i -> (forall Q, is_norm Q -> is_norm (addP P Q)) ->
  is_norm P -> is_norm_rec b Q -> is_norm_rec b (addPX addP P i n Q).
Proof.
rewrite /is_norm => + IHP HP.
elim: Q b n => [c|j m Ql IHQl Qr IHQr]/= b n bi.
  by move=> Hc; apply/is_norm_recW/norm_mkPX.
move=> /and4P[bj HQlaux HQl HQr].
have [ltji|ltij|eqij] := Pos_compareP.
- apply/is_norm_recW/norm_mkPX => //; apply/IHQr/HQr; lia.
- by apply/is_norm_recW/norm_mkPX => //=; rewrite HQlaux HQl HQr/= andbT; lia.
have [mn|k mE|k nE] := Z_pos_subP.
- apply/is_norm_recW/norm_mkPX => //; first exact/IHP/HQl.
  by rewrite eqij.
- apply/is_norm_recW/norm_mkPX => //; last by rewrite eqij.
  by apply/IHP/is_norm_recW/norm_mkPX; rewrite // Pos_leb_1_l.
- by apply/is_norm_recW/norm_mkPX => //; apply/IHQl/HQl/Pos_leb_1_l.
Qed.

Lemma norm_addP P Q : is_norm P -> is_norm Q -> is_norm (addP P Q).
Proof.
rewrite /is_norm; elim: P Q xH => [c|i n Pl IHPl Pr IHPr].
  by move=> ? ?; apply: norm_addCP.
elim=> [c|j m Ql IHQl Qr IHQr] b/=.
  by move=> /and4P[-> -> ->/=] /[swap]; exact: norm_addCP.
have [ltji|ltij|{j}<-] := Pos_compareP.
- move=> /= HP /and4P[-> -> -> ?]/=.
  by apply/IHQr => //=; case/and4P: HP => /= _ -> -> ->; lia.
- move=> /= /and4P[-> -> -> ?] HQ/=.
  by apply/IHPr => //=; case/and4P: HQ => /= _ -> -> ->; lia.
move=> /and4P[bi HPlaux HPl HPr] /and4P[bj HQlaux HQl HQr].
case: Z_pos_subP => [{m} _|{}m _|k Hk].
- exact/is_norm_recW/norm_mkPX/IHPr/HQr/HPr/IHPl/HQl/HPl.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr; first exact/bi.
  by apply/IHPl/is_norm_recW/norm_mkPX => //; exact: Pos_leb_1_l.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr => //.
  apply/norm_addPX/HQl/HPl; first exact/Pos_leb_1_l.
  by move=> Q; exact/IHPl/HPl.
Qed.

Lemma norm_mulCP c P : is_normC c -> is_norm P -> is_norm (mulCP c P).
Proof.
rewrite /mulCP; case: ifP => // _; case: ifP => // _.
rewrite /is_norm => Hc; elim: P xH => [c'|i n Pl IHPl Pr IHPr]/= b.
  exact: is_normC_M.
move=> /and4P[bi HPlaux HPl HPr].
exact/is_norm_recW/norm_mkPX/IHPr/HPr/IHPl/is_normW/HPl.
Qed.

Lemma norm_mulP P Q : is_norm P -> is_norm Q -> is_norm (mulP P Q).
Proof.
move=> + HQ; elim: P => [c|i n Pl IHPl Pr IHPr]/=.
  by move=> ?; apply/norm_mulCP.
rewrite /is_norm/= => /and4P[bi HPlaux HPl HPr].
apply/norm_addPX/IHPr/is_normW/HPr => //; last exact/IHPl/HPl.
by move=> ? ?; apply/norm_addP; first apply/IHPl.
Qed.

Lemma norm_powPpos P Q p : is_norm P -> is_norm Q -> is_norm (powPpos P Q p).
Proof.
elim: p P Q => [p IHp|p IHp|] P Q HP HQ/=; last exact/norm_mulP.
  exact/norm_mulP/HQ/IHp/HQ/IHp/HQ/HP.
exact/IHp/HQ/IHp/HQ/HP.
Qed.

Lemma norm_powPN P n : is_norm P -> is_norm (powPN P n).
Proof. by case: n => //= p HP; apply/norm_powPpos. Qed.

End NormalForm.

(* Refinements *)
Section RefinementsSemiRing.
Context (I : choiceType) (vm : positive -> I).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R).

Context (vm_inj : injective vm).

(* Context (comm_vm_CtoR : forall i c, GRing.comm (vm i) (CtoR c)). *)
Context (oneCneq0 : ~~ eqbC oneC zeroC).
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

Notation eqbP := (@eqbP C eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm_aux := (@is_norm_aux C eqbC zeroC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Lemma eqbCP : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

(* The specification function *)
Definition CPol_to_malg : t C -> {malg R[fmonom I]} :=
  evalP (malgC \o CtoR) (fun i => << fmu (vm i) >>).

Definition CPol_R (p : {malg R[fmonom I]}) (P : t C) : Type :=
  (CPol_to_malg P = p) * is_norm P.

Let eqbPsym : {in is_norm &, symmetric eqbP}.
Proof.
move=> P Q; rewrite 2!unfold_in -2!/(is_norm_rec _ _ _).
elim: P Q xH => [c|i n Pl IHPl Pr IHPr] [c'|i' n' Ql Qr]//=.
  by move=> _ ? ?; rewrite -!eqbCP.
move=> b /and4P[_ _ HPl HPr] /and4P[_ _ HQl HQr].
rewrite (Pos.eqb_sym i) (Pos.eqb_sym n).
case: Pos.eqb_spec HPr HQr => //= {i'}-> HPr HQr.
by rewrite (IHPl _ xH)// (IHPr _ (Pos.succ i)).
Qed.

Lemma eqb_R :
  forall p P, CPol_R p P -> forall p' P', CPol_R p' P' ->
  (p == p') = (eqbP P P').
Proof.
Admitted.

Lemma const_R c : is_normC c -> CPol_R (CtoR c)%:MP (Pc c).
Proof. by []. Qed.

Lemma zero_R : CPol_R 0 zeroP.
Proof. by split; rewrite // /CPol_to_malg/= CtoR_0 rmorph0. Qed.

Lemma one_R : CPol_R 1 oneP.
Proof. by split; rewrite // /CPol_to_malg/= CtoR_1 rmorph1. Qed.

Lemma CPol_to_malg_D : {morph CPol_to_malg : p q / addP p q >-> p + q}.
Proof.
apply/evalDP => /=[? ? /eqbCsound->//||? ?]/=.
  by rewrite CtoR_0 rmorph0.
by rewrite CtoR_D rmorphD.
Qed.

Lemma add_R : forall p P, CPol_R p P -> forall q Q, CPol_R q Q ->
  CPol_R (p + q) (addP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ]; apply/pair/norm_addP => //.
- exact/CPol_to_malg_D.
- by apply oneCneq0.
- by apply is_normC_1.
Qed.

Lemma CPol_to_malg_M : {morph CPol_to_malg : p q / mulP p q >-> p * q}.
Proof.
apply/evalMP => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm [LHS]fgmulgU [RHS]fgmulUg.
apply/eq_bigr => /= j _; rewrite mul1m mulm1.
by rewrite mcoeffU commr_nat.
Qed.

Lemma mul_R : forall p P, CPol_R p P -> forall q Q, CPol_R q Q ->
  CPol_R (p * q) (mulP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ]; apply/pair/norm_mulP => //.
exact/CPol_to_malg_M.
Qed.

Lemma CPol_to_malg_Xn P n :
  CPol_to_malg (powPN P n) = CPol_to_malg P ^+ N.to_nat n.
Proof.
apply/evalXPN => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm [LHS]fgmulgU [RHS]fgmulUg.
apply/eq_bigr => /= j _; rewrite mul1m mulm1.
by rewrite mcoeffU commr_nat.
Qed.

Lemma powN_R : forall p P, CPol_R p P -> forall n n', N.to_nat n' = n ->
  CPol_R (p ^+ n) (powPN P n').
Proof.
move=> _ P [<- normP] _ n <-; apply/pair/norm_powPN => //.
exact/CPol_to_malg_Xn.
Qed.

End RefinementsSemiRing.

Section RefinementsNzSemiRing.
Context (I : choiceType) (vm : positive -> I) (vm_inv : I -> positive).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R) (RtoC : R -> C).

Context (oneCneq0 : ~~ eqbC oneC zeroC).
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

Notation eqbP := (@eqbP C eqbC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Notation CPol_to_malg := (@CPol_to_malg I vm C R CtoR).
Notation CPol_R := (@CPol_R I vm C is_normC eqbC zeroC R CtoR).

Let eqbCP := eqbCP eqbCsound eqbCcomplete.

Let eqb_R (vm_inj : injective vm) :=
  eqb_R vm_inj oneCneq0 is_normC_0 is_normC_1 is_normC_D is_normC_M eqbCsound eqbCcomplete CtoR_0.
Let zero_R := zero_R vm eqbC is_normC_0 CtoR_0.
Let one_R := one_R vm eqbC zeroC is_normC_1 CtoR_1.
Let CPol_to_malg_D := CPol_to_malg_D vm eqbCsound CtoR_0 CtoR_D.
Let CPol_to_malg_M := CPol_to_malg_M vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.
Let CPol_to_malg_Xn := CPol_to_malg_Xn vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.

(* Here we need to assume the coefficient semiring C/R to be non-trivial.     *)
(* We might be able to remove this assumption by redefining [mkXi] (using     *)
(* [mkPinjX]), but we probably don't want C/R to be a trivial ring anyway.    *)
Lemma var_R i : CPol_R << fmu (vm i) >> (mkXi i).
Proof.
split; last first.
  by apply/is_normW/norm_mkXi=> //.
by rewrite [LHS]eval_mkXi /= ?CtoR_0 ?CtoR_1 ?rmorph0//.
Qed.

Let monom_to_CPol (m : fmonom I) : t C :=
  foldr (fun i => mulP (mkXi (vm_inv i)))
    oneP (fmonom_val m).

Definition malg_to_CPol (p : {malg R[fmonom I]}) : t C :=
  foldr (fun m => addP (mulP (Pc (RtoC p@_m)) (monom_to_CPol m)))
    zeroP (msupp p).

Lemma norm_fmonom_to_CPol (p : fmonom I) : is_norm (monom_to_CPol p).
Proof.
rewrite /monom_to_CPol.
elim: (p : seq _) => // i supp IHsupp.
by apply/norm_mulP => //; apply/is_normW/norm_mkXi => //.
Qed.

Lemma norm_malg_to_CPol p : is_norm (malg_to_CPol p).
Proof.
rewrite /malg_to_CPol; elim: (msupp p : seq _) => //= m supp IHsupp.
apply (norm_addP oneCneq0)=> //.
by apply /norm_mulCP/norm_fmonom_to_CPol=> //.
Qed.

Lemma malg_to_CPolK :
  cancel vm_inv vm -> cancel RtoC CtoR -> cancel malg_to_CPol CPol_to_malg.
Proof.
move=> vm_invK RtoCK p.
suff monom_to_CPolK m : CPol_to_malg (monom_to_CPol m) = << m >>.
  rewrite [RHS]monalgE /malg_to_CPol.
  elim: (msupp p : seq _) => [|m supp IHsupp].
    by rewrite /= -zero_R big_nil.
  rewrite CPol_to_malg_D CPol_to_malg_M/= IHsupp big_cons; congr +%R.
  by rewrite monom_to_CPolK /CPol_to_malg/= RtoCK [LHS]fgmulUU mulr1 mul1m.
rewrite /monom_to_CPol [m in RHS]fmonomE.
elim: (m : seq _) => [|i {}m IHm].
  by rewrite /= big_nil CtoR_1.
rewrite CPol_to_malg_M IHm /= expr1 vm_invK CtoR_1 CtoR_0 mulr1 rmorph0 addr0.
by rewrite big_cons [LHS]fgmulUU mul1r.
Qed.

Lemma CPol_to_malgK :
  cancel vm_inv vm -> cancel RtoC CtoR ->
  cancel vm vm_inv -> (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c) ->
  forall P, is_norm P -> eqbP (malg_to_CPol (CPol_to_malg P)) P.
Proof.
move=> vm_invK RtoCK vmK CtoRK P HP.
have vm_inj := can_inj vmK.
suff Hl : CPol_R (CPol_to_malg P) (malg_to_CPol (CPol_to_malg P)).
  by rewrite -(eqb_R vm_inj CtoR_1 CtoR_D CtoR_M Hl (erefl, HP)).
by split; [rewrite malg_to_CPolK | exact: norm_malg_to_CPol].
Qed.

End RefinementsNzSemiRing.

Section RefinementsRing.
Context (I : choiceType) (vm : positive -> I).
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

Notation oppP := (@oppP C oppC).

Notation CPol_R := (@CPol_R I vm C is_normC eqbC zeroC R CtoR).

Let eqbCP := eqbCP eqbCsound eqbCcomplete.

Lemma opp_R : forall p P, CPol_R p P -> CPol_R (- p) (oppP P).
Proof.
move=> _ P [<- normP]; apply/pair/norm_oppP => //; last first.
  by move=> c Hc; rewrite -!eqbCP//= ?is_normC_N// CtoR_0 CtoR_N oppr_eq0.
by apply/evalNP => ?; rewrite /= CtoR_N rmorphN.
Qed.

End RefinementsRing.

End NCPol.
