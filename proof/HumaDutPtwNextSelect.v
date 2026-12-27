From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
Module PtwSelect.
Import PtwThreshold.
Record route := Route { out:Z; b:Z; c:Z; a:Z; l:Z; op: nat; bp:nat; cp:nat; ap:nat; lp:nat;
  u:Z; v:Z; w:Z; ui:nat; vi:nat; wi:nat }.
Definition lane n := match n with
  | 0%nat => Route 329784 329783 329782 329780 160100 522 741 41 116 226 381530 381529 381528 934 933 932
  | 1%nat => Route 329779 329778 329776 329775 160101 523 742 42 117 227 381527 381526 381525 931 930 929
  | 2%nat => Route 329774 329772 329771 329770 160102 524 743 43 118 228 381524 381523 381522 928 927 926
  | 3%nat => Route 329769 329768 329767 329766 160103 525 744 44 119 229 381521 381520 381519 925 924 923
  | 4%nat => Route 329764 329763 329762 329761 160104 526 745 45 120 230 381517 381516 381515 921 920 919
  | 5%nat => Route 329760 329759 329758 329756 160106 527 746 46 121 231 381514 381513 381512 918 917 916
  | 6%nat => Route 329755 329754 329753 329752 160107 528 747 47 122 232 381511 381510 381509 915 914 913
  | 7%nat => Route 329751 329750 329749 329748 160109 529 748 48 123 233 381508 381507 381506 912 911 910
  | 8%nat => Route 329747 329746 329745 329744 160110 530 749 49 124 234 381505 381504 381503 909 908 907
  | _ => Route 329742 329741 329740 329739 160111 531 750 50 125 235 381501 381500 381499 905 904 903
  end.
Definition vpn_tap n:=Tap 158937 20 (Some (Z.of_nat n)) 110 171.
Definition ppn_tap n:=Tap 160008 29 (Some (8+Z.of_nat n)) 406 679.
Definition correct n r :=
  row_at cells 417 (lp r)=Some (assignment (l r) 1 (compare n)) /\
  proper 1 (vpn_tap n) /\ proper 1 (ppn_tap n) /\
  row_at cells 419 (ap r)=Some (assignment (a r) 1 (VExprCond (node (l r))
    (tap_expr 1 (vpn_tap n)) (tap_expr 1 (ppn_tap n)))) /\
  row_at cells 424 (cp r)=Some (assignment (c r) 1 (VExprCond (node 160083) (node (a r)) (node (w r)))) /\
  row_at cells 427 (bp r)=Some (assignment (b r) 1 (VExprCond (node 160082) (node (v r)) (node (c r)))) /\
  row_at cells 431 (op r)=Some (assignment (out r) 1 (VExprCond (node 160081) (node (u r)) (node (b r)))) /\
  input_at (w r) 8 (wi r) /\ input_at (v r) 8 (vi r) /\ input_at (u r) 8 (ui r).
Definition valid st := flag st 160081=false /\ flag st 160082=false /\ flag st 160083=true.
Definition low st n := if level st then pick st 1 (vpn_tap n) else pick st 1 (ppn_tap n).
Lemma controls : located 360 596 160081 1 /\ located 360 597 160082 1 /\ located 360 598 160083 1.
Proof. vm_compute;repeat split. Qed.
Lemma selected_bit d st n : observed d st -> routed d st -> valid st -> (n<10)%nat ->
  correct n (lane n) -> word st (out (lane n)) = low st n.
Proof.
  intros H U [D [E F]] N T. set (r:=lane n) in *.
  destruct T as (L & P & Q & A & C & B & O & W & V & I).
  pose proof (tap_bit _ _ H 160081 360 596 (proj1 controls)) as G1.
  pose proof (tap_bit _ _ H 160082 360 597 (proj1 (proj2 controls))) as G2.
  pose proof (tap_bit _ _ H 160083 360 598 (proj2 (proj2 controls))) as G3.
  rewrite D in G1. rewrite E in G2. rewrite F in G3.
  destruct (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A ltac:(lia)
    (PtwThreshold.select_bit _ _ H _ _ _ _ N L)
    (good_tap _ _ H 1 _ ltac:(lia) P) (good_tap _ _ H 1 _ ltac:(lia) Q)) as [M X].
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ C ltac:(lia) M G3 X (U _ _ _ W)) as Y.
  pose proof (PtwAddress.inactive _ _ H U _ _ _ _ _ _ _ _ _ B ltac:(lia) V G2 (conj M Y)) as Z0.
  exact (MatchFtqBus.same _ _ _ _ _ (PtwAddress.inactive _ _ H U _ _ _ _ _ _ _ _ _ O ltac:(lia) I G1 Z0)).
Qed.
End PtwSelect.
