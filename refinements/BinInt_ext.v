From HB Require Import structures.
From Stdlib Require Import BinPos BinInt Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

HB.instance Definition _ := hasDecEq.Build positive Pos.eqb_spec.

Variant Pos_compare_spec (x y : positive) : comparison -> Set :=
  | Pos_compare_Gt : (y < x)%positive -> Pos_compare_spec Gt
  | Pos_compare_Lt : (x < y)%positive -> Pos_compare_spec Lt
  | Pos_compare_Eq : x = y -> Pos_compare_spec Eq.

Lemma Pos_compareP (x y : positive) : Pos_compare_spec x y (Pos.compare x y).
Proof.
case E : (Pos.compare x y); constructor => //; last exact/Pos.gt_lt.
exact/Pos.compare_eq.
Qed.

Variant Z_pos_sub_spec (x y : positive) : Z -> Set :=
  | Z_pos_sub_Gt z : x = Pos.add y z -> Z_pos_sub_spec (Z.pos z)
  | Z_pos_sub_Lt z : y = Pos.add x z -> Z_pos_sub_spec (Z.neg z)
  | Z_pos_sub_Eq : x = y -> Z_pos_sub_spec Z0.

Lemma Z_pos_subP (x y : positive) : Z_pos_sub_spec x y (Z.pos_sub x y).
Proof.
case E : (Pos.compare x y); move: E.
- by move=> /Pos.compare_eq <-; rewrite Z.pos_sub_diag; constructor.
- move=> /Pos.compare_lt_iff /[dup] ltxy /Z.pos_sub_lt ->; constructor.
  by rewrite Pos.add_comm Pos.sub_add.
move=> /Pos.compare_gt_iff /[dup] ltyx /Z.pos_sub_gt ->; constructor.
by rewrite Pos.add_comm Pos.sub_add.
Qed.

Lemma Pos_add_pred_l (x y : positive) :
  (1 < x)%positive -> Pos.add (Pos.pred x) y = Pos.pred (Pos.add x y).
Proof. lia. Qed.

Lemma Pos_add_pred_r (x y : positive) :
  (1 < y)%positive -> Pos.add x (Pos.pred y) = Pos.pred (Pos.add x y).
Proof. lia. Qed.

Lemma Pos_to_nat_predK (x : positive) : Pos.to_nat x = (Pos.to_nat x).-1.+1.
Proof. exact/esym/ltn_predK/ltP/Pos2Nat.is_pos. Qed.

Lemma Pos_leb_1_l p : (1 <=? p)%positive.
Proof. exact/Pos.leb_le/Pos.le_1_l. Qed.
