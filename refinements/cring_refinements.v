From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.
From mathcomp Require Import zify.
From mathcomp Require Import monalg_ext cring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

Local Arguments Pos.add : simpl never.

(********************************************************)
(* Refinements for multivariate commutative polynomials *)
(********************************************************)
(* p and q is for malg *)
(* P and Q is for CPol *)
Module CPol.
Import CPol.

Local Arguments CPol.evalP : clear simpl.

(* The normal form condition of CPol.t *)
Section NormalForm.
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Notation t := (t C).
Notation eqbP := (eqbP eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkPinjS := (@mkPinjS C).
Notation mkPinjX := (@mkPinjX C eqbC zeroC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation mkX := (@mkX C zeroC oneC).
Notation oppP := (@oppP C oppC).
Notation addPC := (@addPC C addC).
Notation addPX := (@addPX C eqbC zeroC).
Notation addPIX := (@addPIX C eqbC zeroC addC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mapP := (@mapP C).
Notation mapP' := (@mapP' C eqbC zeroC).
Notation mulPC := (@mulPC C eqbC zeroC oneC mulC).
Notation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Notation mulPI := (@mulPI C eqbC zeroC oneC mulC).
Notation mulPIX := (@mulPIX C eqbC zeroC oneC addC mulC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).

Implicit Types (P Q : t).

Definition is_norm_aux P : bool :=
  match P with
  | Pc c => ~~ eqbC c zeroC
  | PinjX i _ _ Q => ~~ Pos.eqb i 1 || ~~ eqbP Q zeroP
  end.

Fixpoint is_norm P : bool :=
  match P with
  | Pc c => is_normC c
  | PinjX i j P Q => [&& is_norm_aux P, is_norm P & is_norm Q]
  end.

Context (oneCneq0 : ~~ eqbC oneC zeroC).
Context (opp_eq0 : forall c, is_normC c -> eqbC (oppC c) zeroC = eqbC c zeroC).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Lemma norm_mkPinjS i P : is_norm P -> is_norm (mkPinjS i P).
Proof. by case: P. Qed.

Lemma norm_mkPinjX i j P Q :
  is_norm P -> is_norm Q -> is_norm (mkPinjX i j P Q).
Proof.
case: P => /=[c|i' j' P' Q'].
  by case: ifP => [_ _|/=-> -> ->//]; apply/norm_mkPinjS.
case: ifP => [/andP[? ?]|Hi']/= /and3P[HP' -> HQ' ->];
  rewrite ?{}HP' ?{}HQ' !andbT//.
by case: i' Q' Hi' => []//= [c|]//= ->.
Qed.

Lemma norm_mkXi i : is_norm (mkXi i).
Proof. by rewrite /= oneCneq0 is_normC_0 is_normC_1. Qed.

Lemma norm_mkX : is_norm mkX.
Proof. exact: norm_mkXi. Qed.

Lemma normNP P : is_norm P -> is_norm (oppP P).
Proof.
elim: P => //= i j P IHP Q IHQ /and3P[+ /[dup] + {}/IHP-> /[dup] + {}/IHQ->].
rewrite !andbT; case: P => [c|[i'|i'|] j' P' [c|]]//=.
  by move=> ? ? ?; rewrite opp_eq0.
by move=> ? /and3P[_ _ ?] _; rewrite opp_eq0.
Qed.

Lemma normDPC P c : is_norm P -> is_normC c -> is_norm (addPC P c).
Proof.
elim: P => /=[?|_ _ P _ Q IHQ /and3P[-> ->]]; last exact: IHQ.
exact: is_normC_D.
Qed.

Lemma normDPX j P P' :
  (forall P', is_norm P' -> is_norm (addP P P')) ->
  is_norm_aux P -> is_norm P -> is_norm P' -> is_norm (addPX addP P j P').
Proof.
move=> IHP HPaux HP.
elim: P' j => /=[c _ ->|i' j' P' IHP' Q' _ j /and3P[HP'aux HP' HQ']].
  by rewrite HPaux HP.
case: i' => [i'|i'|]/=; try by apply/and5P.
have [_|{}j' _|{}j _] := Z_pos_subP.
- exact/norm_mkPinjX/HQ'/IHP.
- by rewrite norm_mkPinjX// IHP//= HP'aux HP'.
exact/norm_mkPinjX/HQ'/IHP'.
Qed.

Lemma normDPIX i j P Q P' :
  (forall P', is_norm P' -> is_norm (addP P P')) ->
  (forall P', is_norm P' -> is_norm (addP Q P')) ->
  is_norm_aux P -> is_norm P -> is_norm Q -> is_norm P' ->
  is_norm (addPIX addP P j Q i P').
Proof.
move=> IHP IHQ HPaux HP HQ.
elim: P' i => /=[c _ nc|i' j' P' _ Q' IHQ' i /and3P[HP'aux HP' HQ']].
  by rewrite HPaux HP normDPC.
have [{IHQ'}_|{}i' _|{}i _] := Z_pos_subP; first last.
- by rewrite /= HP'aux HP' IHQ'.
- by rewrite /= HPaux HP IHQ//= HP'aux HP'.
have [_|{}j' _|{}j _] := Z_pos_subP.
- by rewrite norm_mkPinjX ?IHP ?IHQ.
- by rewrite norm_mkPinjX ?IHP ?IHQ //= HP'aux HP'.
exact/norm_mkPinjX/IHQ/HQ'/normDPX.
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
have [_|{}i' _|{}i _] := Z_pos_subP.
- exact/norm_mkPinjX/IHP/HQ'/IHP'.
- by rewrite norm_mkPinjS// IHP//= HP'aux HP'.
exact/norm_mkPinjX/IHQ'/HQ'/IHP'.
Qed.

Lemma normMPIX i j P Q P' :
  (forall P', is_norm P' -> is_norm (mulP P P')) ->
  (forall P', is_norm P' -> is_norm (mulP Q P')) ->
  is_norm_aux P -> is_norm P -> is_norm Q -> is_norm P' ->
  is_norm (mulPIX mulP j P Q i P').
Proof.
move=> IHP IHQ HPaux HP HQ.
elim: P' i => /=[c i Hc|i' j' P' IHP' Q' IHQ' i /and3P[HP'aux HP' HQ']].
  by rewrite normMPC//= HPaux HP HQ.
have [_|{}i' _|{}i _] := Z_pos_subP.
- by rewrite !normDP// !norm_mkPinjX ?IHP ?IHQ ?norm_mkPinjS// normMPI.
- by rewrite !norm_mkPinjX ?IHP ?IHQ//= HP'aux HP' HQ'.
by rewrite norm_mkPinjX ?IHP' ?IHQ'.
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

Notation eqbP := (@eqbP C eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm_aux := (@is_norm_aux C eqbC zeroC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Let eqbCP : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

(* The specification function *)
Definition CPol_to_malg' (s : positive) : t C -> {malg R[cmonom I]} :=
  evalP (malgC \o CtoR) (fun i => << ucm (vm i) >>)
    +%R *%R (@GRing.exp {malg R[cmonom I]}) s.

Definition CPol_to_malg : t C -> {malg R[cmonom I]} := CPol_to_malg' 1.

Definition CPol_R (p : {malg R[cmonom I]}) (P : t C) : Type :=
  (CPol_to_malg P = p) * is_norm P.

Let eqbPsym : {in is_norm &, symmetric eqbP}.
Proof.
elim=> [c|i j P IHP Q IHQ] [c'|i' j' P' Q']//=.
  by move=> ? ?; rewrite -!eqbCP//.
move=> /and3P[_ HP HQ] /and3P[_ HP' HQ'].
by rewrite (Pos.eqb_sym i) (Pos.eqb_sym j) IHP// IHQ.
Qed.

Let lt_msupp_eval s s' k P : Pos.lt s s' ->
  k \in msupp (CPol_to_malg' s' P) -> k (vm s) = 0%N.
Proof.
elim: P s' k => [c|i j P IHP Q IHQ] s' k ltss'/=.
  by move=> /(fsubsetP (msuppC_le _)) /[!inE] /eqP ->; rewrite cm1.
move=> /(fsubsetP (msuppD_le _ _)) /[!inE] /orP[|]; last by apply: IHQ; lia.
move=> /msuppM_le[k1 [k2 []]]; rewrite expUn.
move=> /(fsubsetP msuppU_le) /[!inE] /eqP-> /IHP + ->.
rewrite cmM => ->; first lia.
rewrite addn0 cmX ucmE; apply/eqP; rewrite muln_eq0 eqb0; apply/orP; right.
by apply/eqP => /vm_inj; lia.
Qed.

Let lt_msupp_eval_PinjX s s' k i j P Q : Pos.lt (Pos.succ s) (i + s') ->
  k \in msupp (CPol_to_malg' s' (PinjX i j P Q)) -> k (vm s) = 0%N.
Proof.
move=> /= ltss' /(fsubsetP (msuppD_le _ _)) /[!inE] /orP[]; last first.
  by apply: lt_msupp_eval; lia.
move=> /msuppM_le[k1 [k2 []]]; rewrite expUn.
move=> /(fsubsetP msuppU_le) /[!inE] /eqP-> + ->.
rewrite cmM cmX ucmE; have [/vm_inj|_] := eqP; first lia.
by rewrite muln0 add0n; apply: lt_msupp_eval; lia.
Qed.

Let div_eval_small s s' P : Pos.lt s s' ->
  divfgm (ucm (vm s)) (CPol_to_malg' s' P) = 0.
Proof.
move=> ltss'; apply/big1_seq => k /andP[] /[swap] /(lt_msupp_eval ltss').
by move=> + /dvdcmPleq /(_ (vm s)) => ->; rewrite cmUU.
Qed.

Let mod_eval_small s s' P : Pos.lt s s' ->
  modfgm (ucm (vm s)) (CPol_to_malg' s' P) = CPol_to_malg' s' P.
Proof.
move=> ltss'.
by rewrite [RHS](divfgm_eq (ucm (vm s))) div_eval_small// mul0r add0r.
Qed.

Let div_eval_PinjX_small s s' i j P Q :
  Pos.lt (Pos.succ s) (i + s') ->
  divfgm (ucm (vm s)) (CPol_to_malg' s' (PinjX i j P Q)) = 0.
Proof.
move=> ltss'; apply/big1_seq => k /andP[] /[swap] /(lt_msupp_eval_PinjX ltss').
by move=> + /dvdcmPleq /(_ (vm s)) => ->; rewrite cmUU.
Qed.

Let mod_eval_PinjX_small s s' i j P Q :
  Pos.lt (Pos.succ s) (i + s') ->
  modfgm (ucm (vm s)) (CPol_to_malg' s' (PinjX i j P Q)) =
    CPol_to_malg' s' (PinjX i j P Q).
Proof.
move=> ltss'.
by rewrite [RHS](divfgm_eq (ucm (vm s))) div_eval_PinjX_small// mul0r add0r.
Qed.

Let div_eval_PinjX s i j P Q :
  divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))
    (CPol_to_malg' s (PinjX i j P Q)) =
  CPol_to_malg' (Pos.pred (i + s)) P.
Proof.
rewrite /= expUn expr1n raddfD/= mulKfgm; have [j' ->] := Pos2Nat.is_succ j.
by rewrite expmnS divfgMm div_eval_small ?raddf0 ?addr0//; lia.
Qed.

Let mod_eval_PinjX s i j P Q :
  modfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))
    (CPol_to_malg' s (PinjX i j P Q)) =
  CPol_to_malg' (i + s) Q.
Proof.
rewrite /= expUn expr1n raddfD/= modfgmMr add0r.
rewrite [RHS](divfgm_eq (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))).
have [j' ->] := Pos2Nat.is_succ j.
rewrite {1}[in RHS]expmnS divfgMm div_eval_small; first lia.
by rewrite raddf0 mul0r add0r.
Qed.

Let norm_aux_neq0 s P : is_norm_aux P -> is_norm P -> CPol_to_malg' s P != 0.
Proof.
elim: P s => /=[c s + Hc|i j P IHP Q _ s].
  by rewrite -eqbCP// CtoR_0  -malgC0E; apply/contra_neq => /malgC_inj ?.
rewrite [is_norm _]/= => Haux /and3P[HPaux HP HQ]; apply/eqP.
move=> /(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
by rewrite div_eval_PinjX raddf0; apply/eqP/IHP.
Qed.

Let norm_aux_mod_neq0 s P : is_norm_aux P -> is_norm P ->
  modfgm (ucm (vm s)) (CPol_to_malg' s P) != 0.
Proof.
elim: P s => [/= c s + Hc|i j P IHP Q _ s].
  rewrite -eqbCP// CtoR_0 modfgmU dvdcm1 cm1_eq1 -malgC0E.
  by apply/contra_neq => /malgC_inj.
rewrite /is_norm_aux -/eq_op [is_norm _]/=.
case: eqVneq => [-> /= Q_neq0|i_neq1 _] /and3P[HPaux HP HQ]; last first.
  rewrite mod_eval_PinjX_small; first by case: i i_neq1 => //; lia.
  apply/contra_neq: (IHP (Pos.pred (i + s)) HPaux HP).
  move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
  by rewrite div_eval_PinjX raddf0 => ->; rewrite raddf0.
rewrite /= Pos.add_1_l Pos.pred_succ; have [{}j ->] := Pos2Nat.is_succ j.
rewrite raddfD/= exprS -mulrA modfgmMr add0r mod_eval_small; first lia.
case: {i j P IHP HPaux HP} Q Q_neq0 HQ => [c + Hc|i j P Q].
  by rewrite /= -eqbCP// CtoR_0 -malgC0E; apply/contra_neq => /malgC_inj.
rewrite [is_norm _]/= => _ /and3P[HPaux HP HQ]; apply/eqP.
move/(f_equal
  (divfgm (expmn (ucm (vm (Pos.pred (i + Pos.succ s)))) (Pos.to_nat j)))).
by rewrite div_eval_PinjX raddf0; apply/eqP/norm_aux_neq0.
Qed.

Let eqb_R_aux s c P :
  is_normC c -> is_norm P -> (CtoR c)%:MP = CPol_to_malg' s P ->
  eqbP P (Pc c).
Proof.
case: P => [/=c' Hc Hc' /malgC_inj /esym /eqP|i j P Q Hc].
  by rewrite eqbCP.
rewrite [is_norm _]/= => /and3P[HPaux HP HQ].
move=> /(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
rewrite div_eval_PinjX divfgmU dvdcm1; have [j' ->] := Pos2Nat.is_succ j.
case: ifP => [/cmP /(_ (vm (Pos.pred (i + s))))|_].
  by rewrite cmX cmUU muln1 cm1.
by move/esym/eqP; rewrite -[_ == _]negbK norm_aux_neq0.
Qed.

Lemma eqb_R :
  forall p P, CPol_R p P -> forall p' P', CPol_R p' P' ->
  (p == p') = (eqbP P P').
Proof.
move=> _ P [<- normP] _ P' [<- normP']; rewrite /CPol_to_malg.
apply/eqP/idP; last first.
  elim: P P' xH normP normP' => [c|i j P IHP Q IHQ].
    by move=> []//= c' s Hc Hc'; rewrite -eqbCP// => /eqP ?; congr _%:MP.
  move=> []// i' j' P' Q' s//= /and3P[_ HP HQ] /and3P[_ HP' HQ'].
  move=> /and4P[/Pos.eqb_spec<- /Pos.eqb_spec<- PP' QQ'].
  by congr (_ * _ + _); [ exact/IHP | exact/IHQ ].
elim: P P' xH normP normP' => [c P'|i j P IHP Q IHQ [c'|i' j' P' Q']] s.
- by move=> ? ?; rewrite eqbPsym// => /eqb_R_aux; apply.
- by move=> ? ? /esym/eqb_R_aux; apply.
rewrite [is_norm _]/= => /and3P[HPaux HP HQ].
rewrite [is_norm _]/= => /and3P[HP'aux HP' HQ'] Heq.
have {}IHP := IHP _ _ HP HP'.
have {HQ HQ'}IHQ := IHQ _ _ HQ HQ'.
have eqii': i = i'.
  apply/contra_eq: Heq => neqii' {IHP IHQ}.
  wlog ltii': i j P Q i' j' P' Q' HPaux HP HP'aux HP' {neqii'} / Pos.lt i i'.
    have [?|[eqii'|?]] := Pos.lt_total i i'.
    - exact.
    - by move: neqii'; rewrite eqii' eq_refl.
    by rewrite eq_sym; exact.
  apply/eqP.
  move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
  rewrite div_eval_PinjX; have [{}j ->] := Pos2Nat.is_succ j.
  rewrite expmnS divfgMm [in RHS]div_eval_PinjX_small; first lia.
  by rewrite raddf0; apply/eqP/norm_aux_neq0.
move: Heq; rewrite -{i'}eqii' => Heq.
have eqjj': j = j'.
  apply/contra_eq: Heq => neqjj' {IHP IHQ}.
  wlog ltjj': j P Q j' P' Q' HPaux HP HP'aux HP' {neqjj'} / Pos.lt j j'.
    have [?|[eqjj'|?]] := Pos.lt_total j j'.
    - exact.
    - by move: neqjj'; rewrite eqjj' eq_refl.
    by rewrite eq_sym; exact.
  apply/eqP.
  move/(f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j)))).
  rewrite div_eval_PinjX /=.
  have {ltjj'} ->: j' = (j + (j' - j))%positive by lia.
  rewrite Pos2Nat.inj_add exprD -mulrA raddfD/= expUn expr1n mulKfgm.
  have [j'' ->] := Pos2Nat.is_succ j.
  rewrite expmnS divfgMm div_eval_small ?raddf0 ?addr0; first lia.
  have [{j' j''}j ->] := Pos2Nat.is_succ (j' - j).
  move/(f_equal (modfgm (ucm (vm (Pos.pred (i + s)))))).
  by rewrite exprS -mulrA modfgmMr; apply/eqP/norm_aux_mod_neq0.
move: Heq; rewrite -{j'}eqjj' => Heq.
move:
  (f_equal (divfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))) Heq)
  (f_equal (modfgm (expmn (ucm (vm (Pos.pred (i + s)))) (Pos.to_nat j))) Heq).
by rewrite !div_eval_PinjX !mod_eval_PinjX/= !Pos.eqb_refl => /IHP -> /IHQ ->.
Qed.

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
move=> _ P [<- normP] _ Q [<- normQ]; apply/pair/normDP => //.
exact/CPol_to_malg_D.
Qed.

Lemma CPol_to_malg_M : {morph CPol_to_malg : p q / mulP p q >-> p * q}.
Proof.
apply/evalMP => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm [LHS]fgmulgU [RHS]fgmulUg.
by apply/eq_bigr => /= j _; rewrite mul1r mulr1 mulmC.
Qed.

Lemma mul_R : forall p P, CPol_R p P -> forall q Q, CPol_R q Q ->
  CPol_R (p * q) (mulP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ]; apply/pair/normMP => //.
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
by apply/eq_bigr => /= j _; rewrite mul1r mulr1 mulmC.
Qed.

Lemma powN_R : forall p P, CPol_R p P -> forall n n', N.to_nat n' = n ->
  CPol_R (p ^+ n) (powPN P n').
Proof.
move=> _ P [<- normP] _ n <-; apply/pair/normXPN => //.
exact/CPol_to_malg_Xn.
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

Notation eqbP := (@eqbP C eqbC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Let eqbCP : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

Notation CPol_to_malg := (@CPol_to_malg I vm C R CtoR).
Notation CPol_R := (@CPol_R I vm C is_normC eqbC zeroC R CtoR).

Let eqb_R (vm_inj : injective vm) :=
  eqb_R vm_inj is_normC_0 is_normC_1 eqbCsound eqbCcomplete CtoR_0.
Let zero_R := zero_R vm eqbC is_normC_0 CtoR_0.
Let one_R := one_R vm eqbC zeroC is_normC_1 CtoR_1.
Let CPol_to_malg_D := CPol_to_malg_D vm eqbCsound CtoR_0 CtoR_D.
Let CPol_to_malg_M := CPol_to_malg_M vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.
Let CPol_to_malg_Xn := CPol_to_malg_Xn vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.

(* Here we need to assume the coefficient semiring C/R to be non-trivial.     *)
(* We might be able to remove this assumption by redefining [mkXi] (using     *)
(* [mkPinjX]), but we probably don't want C/R to be a trivial ring anyway.    *)
Lemma var_R i : CPol_R << ucm (vm i) >> (mkXi i).
Proof.
split; last first.
  apply/norm_mkXi => //; apply/negP => /eqbCsound; rewrite CtoR_0 CtoR_1.
  by apply/eqP; rewrite oner_neq0.
rewrite [LHS]eval_mkXi /= ?CtoR_0 ?CtoR_1 ?rmorph0//.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

(* The implementation function *)
Let monom_to_CPol (m : cmonom I) : t C :=
  foldr (fun i => mulP (powPN (mkXi (vm_inv i)) (N.of_nat (m i))))
    oneP (finsupp m).

Definition malg_to_CPol (p : {malg R[cmonom I]}) : t C :=
  foldr (fun m => addP (mulP (Pc (RtoC p@_m)) (monom_to_CPol m)))
    zeroP (msupp p).

Lemma norm_malg_to_CPol p : is_norm (malg_to_CPol p).
Proof.
rewrite /malg_to_CPol; elim: (msupp p : seq _) => //= m supp IHsupp.
apply/normDP => //; apply/normMCP; rewrite // /monom_to_CPol.
elim: (finsupp m : seq _) => //= i {}supp {}IHsupp.
apply/normMP => //; apply/normXPN => //; apply/norm_mkXi => //.
by apply/negP => /eqbCsound; apply/eqP; rewrite CtoR_1 CtoR_0 oner_neq0.
Qed.

Lemma malg_to_CPolK :
  cancel vm_inv vm -> cancel RtoC CtoR -> cancel malg_to_CPol CPol_to_malg.
Proof.
move=> vm_invK RtoCK p.
have monom_to_CPolK m : CPol_to_malg (monom_to_CPol m) = << m >>.
  rewrite [m in RHS]cmonomE /monom_to_CPol.
  elim: (finsupp m : seq _) => [|i supp IHsupp].
    by rewrite !big_nil/= one_R.
  rewrite CPol_to_malg_M CPol_to_malg_Xn Nnat.Nat2N.id IHsupp big_cons.
  by rewrite var_R vm_invK expUn expr1n [LHS]fgmulUU mul1r.
rewrite [RHS]monalgE /malg_to_CPol.
elim: (msupp p : seq _) => [|m supp IHsupp].
  by rewrite /= zero_R big_nil.
rewrite CPol_to_malg_D CPol_to_malg_M/= IHsupp big_cons; congr +%R.
by rewrite monom_to_CPolK /CPol_to_malg/= RtoCK [LHS]fgmulUU mulr1 mul1m.
Qed.

Lemma CPol_to_malgK :
  cancel vm_inv vm -> cancel RtoC CtoR ->
  cancel vm vm_inv -> (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c) ->
  forall P, is_norm P -> eqbP (malg_to_CPol (CPol_to_malg P)) P.
Proof.
move=> vm_invK RtoCK vmK CtoRK P HP.
have vm_inj := can_inj vmK.
suff Hl : CPol_R (CPol_to_malg P) (malg_to_CPol (CPol_to_malg P)).
  by rewrite -(eqb_R vm_inj Hl (erefl, HP)).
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

Let eqbCP : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

Notation CPol_R := (@CPol_R I vm C is_normC eqbC zeroC R CtoR).

Lemma opp_R : forall p P, CPol_R p P -> CPol_R (- p) (oppP P).
Proof.
move=> _ P [<- normP]; apply/pair/normNP => //; last first.
  by move=> c Hc; rewrite -!eqbCP//= ?is_normC_N// CtoR_0 CtoR_N oppr_eq0.
by apply/evalNP => ?; rewrite /= CtoR_N rmorphN.
Qed.

End RefinementsRing.

End CPol.
