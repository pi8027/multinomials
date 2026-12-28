From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.
From mathcomp Require Import zify.
From mathcomp Require Import BinInt_ext monalg_ext pseudo_opposite cring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory CMonalg.

Local Arguments CPol.evalP : clear simpl.
Local Arguments Pos.add : simpl never.
Local Arguments Pos.eqb : simpl never.

(********************************************************)
(* Refinements for multivariate commutative polynomials *)
(********************************************************)
(* p and q is for malg *)
(* P and Q is for CPol *)
Module CPol.
Import CPol.

(* The normal form condition of CPol.t *)
Section NormalForm.
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Abbreviation t := (t C).
Abbreviation eqbP := (eqbP eqbC).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation mkPinjS := (@mkPinjS C).
Abbreviation mkPinjX := (@mkPinjX C eqbC zeroC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation mkX := (@mkX C zeroC oneC).
Abbreviation oppP := (@oppP C oppC).
Abbreviation addPC := (@addPC C addC).
Abbreviation addPX := (@addPX C eqbC zeroC).
Abbreviation addPIX := (@addPIX C eqbC zeroC addC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mapP := (@mapP C).
Abbreviation mapP' := (@mapP' C eqbC zeroC).
Abbreviation mulPC := (@mulPC C eqbC zeroC oneC mulC).
Abbreviation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Abbreviation mulPI := (@mulPI C eqbC zeroC oneC mulC).
Abbreviation mulPIX := (@mulPIX C eqbC zeroC oneC addC mulC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).

Implicit Types (P Q : t).

(* [is_norm_aux P] returns [true] if [P] is divisible by [X_1]. *)
Definition is_norm_aux P : bool :=
  match P with
  | Pc c => eqbC c zeroC
  | PinjX i _ _ Q => (i == xH) && eqbP Q zeroP
  end.

Fixpoint is_norm P : bool :=
  match P with
  | Pc c => is_normC c
  | PinjX i j P Q => [&& ~~ is_norm_aux P, is_norm P & is_norm Q]
  end.

Context (oneCneq0 : ~~ eqbC oneC zeroC).
Context (opp_eq0 : forall c, is_normC c -> eqbC (oppC c) zeroC = eqbC c zeroC).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Lemma norm0P : is_norm zeroP. Proof. exact: is_normC_0. Qed.

Lemma norm1P : is_norm oneP. Proof. exact: is_normC_1. Qed.

Lemma norm_mkPinjS i P : is_norm P -> is_norm (mkPinjS i P).
Proof. by case: P. Qed.

Lemma norm_mkPinjX i j P Q :
  is_norm P -> is_norm Q -> is_norm (mkPinjX i j P Q).
Proof.
case: P => /=[c|i' j' P' Q'].
  by case: ifP => /=[_ _|-> -> ->//]; apply/norm_mkPinjS.
by case: ifP => /=[/andP[? ?]|->] /and3P[-> -> // -> ->].
Qed.

Lemma norm_mkXi i : is_norm (mkXi i).
Proof. by rewrite /= oneCneq0 is_normC_0 is_normC_1. Qed.

Lemma norm_mkX : is_norm mkX.
Proof. exact: norm_mkXi. Qed.

Lemma normNP P : is_norm P -> is_norm (oppP P).
Proof.
elim: P => //= i j P IHP Q IHQ /and3P[+ /[dup] + {}/IHP-> {}/IHQ->].
rewrite !andbT; case: P => [c|i' j' P' [c|]]//=.
  by move=> ? ?; rewrite opp_eq0.
by case: eqP => //= _ ? /and3P[_ _ ?]; rewrite opp_eq0.
Qed.

Lemma normDPC P c : is_norm P -> is_normC c -> is_norm (addPC P c).
Proof.
elim: P => /=[?|_ _ P _ Q IHQ /and3P[-> ->]]; last exact: IHQ.
exact: is_normC_D.
Qed.

Lemma normDPX j P P' :
  (forall P', is_norm P' -> is_norm (addP P P')) ->
  ~~ is_norm_aux P -> is_norm P -> is_norm P' -> is_norm (addPX addP P j P').
Proof.
move=> IHP HPaux HP.
elim: P' j => /=[c _ ->|i' j' P' IHP' Q' _ j /and3P[HP'aux HP' HQ']].
  by rewrite HPaux HP.
case: i' => [i'|i'|]/=; try by apply/and5P.
have [{}j' _|{}j _|_] := Z_pos_subP.
- exact/norm_mkPinjX/HQ'/IHP/and3P.
- exact/norm_mkPinjX/HQ'/IHP'.
- exact/norm_mkPinjX/HQ'/IHP.
Qed.

Lemma normDPIX i j P Q P' :
  (forall P', is_norm P' -> is_norm (addP P P')) ->
  (forall P', is_norm P' -> is_norm (addP Q P')) ->
  ~~ is_norm_aux P -> is_norm P -> is_norm Q -> is_norm P' ->
  is_norm (addPIX addP P j Q i P').
Proof.
move=> IHP IHQ HPaux HP HQ.
elim: P' i => /=[c _ nc|i' j' P' _ Q' IHQ' i /and3P[HP'aux HP' HQ']].
  by rewrite HPaux HP normDPC.
have [{}i' _|{}i _|{IHQ'}_] := Z_pos_subP.
- by rewrite /= HPaux HP IHQ//= HP'aux HP'.
- by rewrite /= HP'aux HP' IHQ'.
have [{}j' _|{}j _|_] := Z_pos_subP.
- exact/norm_mkPinjX/IHQ/HQ'/IHP/and3P.
- exact/norm_mkPinjX/IHQ/HQ'/normDPX.
- exact/norm_mkPinjX/IHQ/HQ'/IHP.
Qed.

Lemma normDP P P' : is_norm P -> is_norm P' -> is_norm (addP P P').
Proof.
elim: P P' => /=[c P' ? ?|i j P + Q + P' /and3P[? HP HQ]]; first exact/normDPC.
by move=> /(_ _ HP) IHP /(_ _ HQ) IHQ; exact/normDPIX.
Qed.

Lemma norm_mapP f P :
  {in is_normC, forall c, is_normC (f c)} -> is_norm P -> is_norm (mapP' f P).
Proof.
move=> norm_f; elim: P => [c|i j P IHP Q IHQ /= /and3P[_ HP HQ]].
  exact: norm_f.
exact/norm_mkPinjX/IHQ/HQ/IHP/HP.
Qed.

Lemma normMPC P c : is_norm P -> is_normC c -> is_norm (mulPC P c).
Proof.
rewrite /mulPC; case: ifP => // _; case: ifP => // _ HP Hc.
by apply/norm_mapP => // c' Hc'; exact: is_normC_M.
Qed.

Lemma normMCP c P : is_normC c -> is_norm P -> is_norm (mulCP c P).
Proof.
rewrite /mulCP; case: ifP => // _; case: ifP => // _ Hc HP.
by apply/norm_mapP => // c'; exact: is_normC_M.
Qed.

Lemma normMPI i P P' :
  (forall P', is_norm P' -> is_norm (mulP P P')) ->
  is_norm P -> is_norm P' -> is_norm (mulPI mulP P i P').
Proof.
move=> IHP HP.
elim: P' i => /=[c i Hc|i' j' P' IHP' Q' IHQ' i /and3P[HP'aux HP' HQ']].
  exact/norm_mkPinjS/normMPC.
have [{}i' _|{}i _|_] := Z_pos_subP.
- exact/norm_mkPinjS/IHP/and3P.
- exact/norm_mkPinjX/IHQ'/HQ'/IHP'.
- exact/norm_mkPinjX/IHP/HQ'/IHP'.
Qed.

Lemma normMPIX i j P Q P' :
  (forall P', is_norm P' -> is_norm (mulP P P')) ->
  (forall P', is_norm P' -> is_norm (mulP Q P')) ->
  ~~ is_norm_aux P -> is_norm P -> is_norm Q -> is_norm P' ->
  is_norm (mulPIX mulP j P Q i P').
Proof.
move=> IHP IHQ HPaux HP HQ.
elim: P' i => /=[c i Hc|i' j' P' IHP' Q' IHQ' i /and3P[HP'aux HP' HQ']].
  by rewrite normMPC//= HPaux HP HQ.
have [{}i' _|{}i _|_] := Z_pos_subP.
- by rewrite !norm_mkPinjX ?IHP ?IHQ//= HP'aux HP' HQ'.
- by rewrite norm_mkPinjX ?IHP' ?IHQ'.
- by rewrite !normDP// !norm_mkPinjX ?IHP ?IHQ ?norm_mkPinjS// normMPI.
Qed.

Lemma normMP P P' : is_norm P -> is_norm P' -> is_norm (mulP P P').
Proof.
elim: P P' => /=[c P' Hc|i j P + Q + Q' /and3P[? HP HQ]]; first exact/normMCP.
by move=> /(_ _ HP) IHP /(_ _ HQ) IHQ; exact/normMPIX.
Qed.

Lemma normXPpos P Q n : is_norm P -> is_norm Q -> is_norm (powPpos P Q n).
Proof. by elim: n P => [n IHn|n IHn|] P HP HQ/=; rewrite ?normMP// !IHn. Qed.

Lemma normXPN P n : is_norm P -> is_norm (powPN P n).
Proof. by case: n => //= n; exact/normXPpos. Qed.

End NormalForm.

(* Refinements *)
Section RefinementsSemiRing.
Context (I : choiceType) (vm : positive -> I).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R).

Context (vm_inj : injective vm).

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

Abbreviation eqbP := (@eqbP C eqbC).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation is_norm_aux := (@is_norm_aux C eqbC zeroC).
Abbreviation is_norm := (@is_norm C is_normC eqbC zeroC).

Lemma eqbCE : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

(* The specification function *)
Definition spec' : positive -> t C -> {malg R[cmonom I]} :=
  evalP (malgC \o CtoR) (fun i => << ucm (vm i) >>).

Definition spec : t C -> {malg R[cmonom I]} := spec' 1.

Definition t_R (p : {malg R[cmonom I]}) (P : t C) : Type :=
  (spec P = p) * is_norm P.

Let lt_msupp_eval s s' k P : Pos.lt s s' ->
  k \in msupp (spec' s' P) -> k (vm s) = 0%N.
Proof.
elim: P s' k => [c|i j P IHP Q IHQ] s' k ltss'/=.
  by move=> /(fsubsetP (msuppC_le _)) /[!inE] /eqP ->; rewrite cm1.
rewrite expUn => /(fsubsetP (msuppD_le _ _)) /[!inE] /orP[|/IHQ->//]; last lia.
move=> /msuppM_le[_ [{}k [/(fsubsetP msuppU_le) /[!inE] /eqP-> HP ->]]].
apply/eqP; rewrite cmM cmX ucmE addn_eq0 muln_eq0 eqb0 (inj_eq vm_inj).
rewrite (IHP _ _ _ HP) /eq_op/=; lia.
Qed.

Let lt_msupp_eval_PinjX s s' k i j P Q : Pos.lt (Pos.succ s) (i + s') ->
  k \in msupp (spec' s' (PinjX i j P Q)) -> k (vm s) = 0%N.
Proof.
rewrite /= expUn => ltss' /(fsubsetP (msuppD_le _ _)) /[!inE].
move=> /orP[|/lt_msupp_eval->//]; last lia.
move=> /msuppM_le[_ [{}k [/(fsubsetP msuppU_le) /[!inE] /eqP-> HP ->]]].
apply/eqP; rewrite cmM cmX ucmE addn_eq0 muln_eq0 eqb0 (inj_eq vm_inj).
by rewrite (lt_msupp_eval _ HP) /eq_op/=; lia.
Qed.

Let div_eval_small s s' P : Pos.lt s s' -> divfgm (ucm (vm s)) (spec' s' P) = 0.
Proof.
move=> ltss'; apply/big1_seq => k /andP[] /[swap] /(lt_msupp_eval ltss').
by move=> + /dvdmPleq /(_ (vm s)) => ->; rewrite cmUU.
Qed.

Let mod_eval_small s s' P : Pos.lt s s' ->
  modfgm (ucm (vm s)) (spec' s' P) = spec' s' P.
Proof.
move=> ltss'.
by rewrite [RHS](divfgm_eq (ucm (vm s))) div_eval_small// mulr0 add0r.
Qed.

Let div_eval_PinjX_small s s' i j P Q :
  Pos.lt (Pos.succ s) (i + s') ->
  divfgm (ucm (vm s)) (spec' s' (PinjX i j P Q)) = 0.
Proof.
move=> ltss'; apply/big1_seq => k /andP[] /[swap] /(lt_msupp_eval_PinjX ltss').
by move=> + /dvdmPleq /(_ (vm s)) => ->; rewrite cmUU.
Qed.

Let mod_eval_PinjX_small s s' i j P Q :
  Pos.lt (Pos.succ s) (i + s') ->
  modfgm (ucm (vm s)) (spec' s' (PinjX i j P Q)) = spec' s' (PinjX i j P Q).
Proof.
move=> ltss'.
by rewrite [RHS](divfgm_eq (ucm (vm s))) div_eval_PinjX_small// mulr0 add0r.
Qed.

Let div_eval_PinjX s i j P Q :
  divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))
    (spec' s (PinjX i j P Q)) =
  spec' (Pos.pred (i + s)) P.
Proof.
rewrite /= expUn expr1n raddfD/= mulKfgm Pos_to_nat_predK.
by rewrite expmnS divfgMm div_eval_small ?raddf0 ?addr0//; lia.
Qed.

Let mod_eval_PinjX s i j P Q :
  modfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))
    (spec' s (PinjX i j P Q)) =
  spec' (i + s) Q.
Proof.
rewrite /= expUn expr1n raddfD/= modfgmMr add0r.
rewrite [RHS](divfgm_eq (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))).
rewrite {2}[in RHS]Pos_to_nat_predK expmnS divfgMm div_eval_small; first lia.
by rewrite raddf0 mulr0 add0r.
Qed.

Let eqP0_norm_aux P : eqbP P zeroP -> is_norm_aux P.
Proof. by case: P. Qed.

Let norm_eq0 s P : is_norm P -> spec' s P = 0 -> eqbP P zeroP.
Proof.
elim: P s => [c s ?/=|i j P IHP Q _ s].
  by rewrite -eqbCE// CtoR_0 -malgC0E => /malgC_inj->.
rewrite [is_norm _]/= => /[swap] + /and3P[+ HP _].
move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
by rewrite div_eval_PinjX raddf0 => /(IHP _ HP) /eqP0_norm_aux->.
Qed.

Let mod_eq0_norm_aux s P :
  is_norm P -> modfgm (ucm (vm s)) (spec' s P) = 0 -> is_norm_aux P.
Proof.
case: P s => [/=c s Hc|i j P Q s].
  by rewrite -eqbCE// CtoR_0 modfgmU dvdm1 cm1_eq1 -malgC0E => /malgC_inj->.
rewrite /is_norm_aux [is_norm _]/=.
case: eqVneq => [->|i_neq1] /and3P[HPaux HP HQ].
  rewrite /= Pos.add_1_l Pos.pred_succ Pos_to_nat_predK raddfD/= exprS -mulrA.
  by rewrite modfgmMr add0r mod_eval_small; first lia; exact: norm_eq0.
rewrite mod_eval_PinjX_small; first by case: i i_neq1 => //; lia.
move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
rewrite div_eval_PinjX raddf0.
by move: HPaux => /[swap] /(norm_eq0 HP) /eqP0_norm_aux ->.
Qed.

Let eqb_R_aux s c P :
  is_normC c -> is_norm P -> (CtoR c)%:MP = spec' s P -> eqbP (Pc c) P.
Proof.
case: P => [/=c' Hc Hc' /malgC_inj /eqP|i j P Q Hc]; first by rewrite eqbCE.
rewrite [is_norm _]/= => /[swap] + /and3P[+ HP HQ].
move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
rewrite div_eval_PinjX divfgmU dvdm1 Pos_to_nat_predK.
case: ifP => [|_ /esym /(norm_eq0 HP) /eqP0_norm_aux->//].
by move=> /cmP /(_ (vm (Pos.pred (i + s)))); rewrite cmX cmUU muln1 cm1.
Qed.

Lemma eqb_R :
  forall p P, t_R p P -> forall p' P', t_R p' P' -> (p == p') = eqbP P P'.
Proof.
move=> _ P [<- normP] _ P' [<- normP']; rewrite /spec.
apply/eqP/idP; last first.
  elim: P P' xH {normP normP'} => [c|i j P IHP Q IHQ] [c'|i' j' P' Q'] s //=.
    by move=> /eqbCsound->.
  by move=> /and4P[/eqP<- /eqP<- /IHP<- /IHQ<-].
elim: P P' xH normP normP' => [c P'|i j P IHP Q IHQ [c'|i' j' P' Q']] s.
- by move=> ? ? /eqb_R_aux; apply.
- by move=> ? ? /esym/eqb_R_aux; apply.
rewrite [is_norm _]/= => /and3P[HPaux HP HQ].
rewrite [is_norm _]/= => /and3P[HP'aux HP' HQ'] Heq.
have {}IHP := IHP _ _ HP HP'.
have {HQ HQ'}IHQ := IHQ _ _ HQ HQ'.
have eqii': i = i'.
  apply/contra_eq: Heq => neqii' {IHP IHQ}.
  wlog ltii': i j P Q i' j' P' Q' HPaux HP HP'aux HP' {neqii'} / Pos.lt i i'.
    case: (Pos_compareP i i') neqii' => [? ?|? ?|->]; last by rewrite eqxx.
      by rewrite eq_sym; exact.
    exact.
  apply/contraNneq: HPaux.
  move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
  rewrite div_eval_PinjX Pos_to_nat_predK expmnS divfgMm.
  rewrite [in RHS]div_eval_PinjX_small; first lia.
  by rewrite raddf0 => /(norm_eq0 HP) /eqP0_norm_aux.
move: eqii' Heq => {i'}<- Heq.
have eqjj': j = j'.
  apply/contra_eq: Heq => neqjj' {IHP IHQ}.
  wlog ltjj': j P Q j' P' Q' HPaux HP HP'aux HP' {neqjj'} / Pos.lt j j'.
    case: (Pos_compareP j j') neqjj' => [? ?|? ?|->]; last by rewrite eqxx.
      by rewrite eq_sym; exact.
    exact.
  apply/contraNneq: HPaux.
  move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
  rewrite div_eval_PinjX/= -(Pos.sub_add _ _ ltjj') [Pos.add _ j]Pos.add_comm.
  rewrite Pos2Nat.inj_add exprD -mulrA raddfD/= expUn expr1n mulKfgm.
  rewrite (Pos_to_nat_predK j) expmnS divfgMm div_eval_small; first lia.
  rewrite raddf0 addr0 => /(f_equal (modfgm (ucm (vm (Pos.pred (i + s)))))).
  by rewrite Pos_to_nat_predK exprS -mulrA modfgmMr; apply: mod_eq0_norm_aux.
move: eqjj' Heq => {j'}<- Heq.
move:
  (f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))) Heq)
  (f_equal (modfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))) Heq).
by rewrite !div_eval_PinjX !mod_eval_PinjX/= !Pos.eqb_refl => /IHP -> /IHQ ->.
Qed.

Lemma const_R c : is_normC c -> t_R (CtoR c)%:MP (Pc c).
Proof. by []. Qed.

Lemma zero_R : t_R 0 zeroP.
Proof. by split; rewrite // /spec/= CtoR_0 rmorph0. Qed.

Lemma one_R : t_R 1 oneP.
Proof. by split; rewrite // /spec/= CtoR_1 rmorph1. Qed.

Lemma spec_D : {morph spec : p q / addP p q >-> p + q}.
Proof.
apply/evalDP => /=[? ? /eqbCsound->//||? ?]/=.
  by rewrite CtoR_0 rmorph0.
by rewrite CtoR_D rmorphD.
Qed.

Lemma add_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p + q) (addP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ].
by split; [exact/spec_D | exact/normDP].
Qed.

Lemma spec_M : {morph spec : p q / mulP p q >-> p * q}.
Proof.
apply/evalMP => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm mulfgU mulUfg.
by apply/eq_bigr => /= j _; rewrite mul1r mulr1 mulmC.
Qed.

Lemma mul_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p * q) (mulP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ].
by split; [exact/spec_M | exact/normMP].
Qed.

Lemma spec_Xn P n : spec (powPN P n) = spec P ^+ N.to_nat n.
Proof.
apply/evalXPN => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm mulfgU mulUfg.
by apply/eq_bigr => /= j _; rewrite mul1r mulr1 mulmC.
Qed.

Lemma powN_R : forall p P, t_R p P -> forall n n', N.to_nat n' = n ->
  t_R (p ^+ n) (powPN P n').
Proof.
by move=> _ P [<- normP] _ n <-; split; [exact/spec_Xn | exact/normXPN].
Qed.

End RefinementsSemiRing.

Section RefinementsNzSemiRing.
Context (I : choiceType) (vm : positive -> I) (vm_inv : I -> positive).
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

Abbreviation eqbP := (@eqbP C eqbC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation is_norm := (@is_norm C is_normC eqbC zeroC).

Abbreviation spec := (@spec I vm C R CtoR).
Abbreviation t_R := (@t_R I vm C is_normC eqbC zeroC R CtoR).

Let oneCneq0 : ~~ eqbC oneC zeroC.
Proof. by apply/negP => /eqbCsound/eqP; rewrite CtoR_0 CtoR_1 oner_eq0. Qed.

Let eqb_R (vm_inj : injective vm) :=
  eqb_R vm_inj is_normC_0 is_normC_1 eqbCsound eqbCcomplete CtoR_0.
Let zero_R := zero_R vm eqbC is_normC_0 CtoR_0.
Let one_R := one_R vm eqbC zeroC is_normC_1 CtoR_1.
Let spec_D := spec_D vm eqbCsound CtoR_0 CtoR_D.
Let spec_M := spec_M vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.
Let spec_Xn := spec_Xn vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.

(* Here we need to assume the coefficient semiring C/R to be non-trivial.     *)
(* We might be able to remove this assumption by redefining [mkXi] (using     *)
(* [mkPinjX]), but we probably don't want C/R to be a trivial ring anyway.    *)
Lemma var_R i : t_R << ucm (vm i) >> (mkXi i).
Proof.
split; last by apply/norm_mkXi; rewrite // oneCneq0.
rewrite [LHS]eval_mkXi /= ?CtoR_0 ?CtoR_1 ?rmorph0//.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

(* The implementation function *)
Let implem_monom (m : cmonom I) : t C :=
  foldr (fun i => mulP (powPN (mkXi (vm_inv i)) (N.of_nat (m i))))
    oneP (finsupp m).

Definition implem (p : {malg R[cmonom I]}) : t C :=
  foldr (fun m => addP (mulP (Pc (RtoC p@_m)) (implem_monom m)))
    zeroP (msupp p).

Lemma norm_implem p : is_norm (implem p).
Proof.
rewrite /implem; elim: (msupp p : seq _) => //= m supp IHsupp.
apply/normDP => //; apply/normMCP; rewrite // /implem_monom.
elim: (finsupp m : seq _) => //= i {}supp {}IHsupp.
by apply/normMP/IHsupp/normXPN => //; apply/norm_mkXi; rewrite // oneCneq0.
Qed.

Lemma implemK : cancel vm_inv vm -> cancel RtoC CtoR -> cancel implem spec.
Proof.
move=> vm_invK RtoCK p.
have implem_monomK m : spec (implem_monom m) = << m >>.
  rewrite [m in RHS]cmonomE /implem_monom.
  elim: (finsupp m : seq _) => [|i supp IHsupp].
    by rewrite !big_nil/= one_R.
  rewrite spec_M spec_Xn Nnat.Nat2N.id IHsupp big_cons.
  by rewrite var_R vm_invK expUn expr1n mulfgUU mul1r.
rewrite [RHS]monalgE /implem.
elim: (msupp p : seq _) => [|m supp IHsupp].
  by rewrite /= zero_R big_nil.
rewrite spec_D spec_M/= IHsupp big_cons; congr +%R.
by rewrite implem_monomK /spec/= RtoCK mulfgUU mulr1 mul1m.
Qed.

Lemma specK :
  cancel vm_inv vm -> cancel RtoC CtoR ->
  cancel vm vm_inv -> (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c) ->
  forall P, is_norm P -> eqbP (implem (spec P)) P.
Proof.
move=> vm_invK RtoCK vmK CtoRK P HP.
suff Hl : t_R (spec P) (implem (spec P)).
  by rewrite -(eqb_R (can_inj vmK) Hl (erefl, HP)).
by split; [rewrite implemK | exact: norm_implem].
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

Abbreviation oppP := (@oppP C oppC).

Abbreviation spec := (@spec I vm C R CtoR).
Abbreviation t_R := (@t_R I vm C is_normC eqbC zeroC R CtoR).

Let eqbCE := eqbCE eqbCsound eqbCcomplete.

Lemma spec_N : {morph spec : p / oppP p >-> - p}.
Proof. by apply/evalNP => ? /=; rewrite CtoR_N raddfN. Qed.

Lemma opp_R : forall p P, t_R p P -> t_R (- p) (oppP P).
Proof.
move=> _ P [<- normP]; split; first exact/spec_N.
apply/normNP => // c Hc.
by rewrite -!eqbCE//= ?is_normC_N// CtoR_0 CtoR_N oppr_eq0.
Qed.

End RefinementsRing.

End CPol.
