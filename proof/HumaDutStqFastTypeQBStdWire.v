From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWrite.
Module StqFastTypeQBStdWire.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCond.
Definition stages:=[
 (Stage (ReadZero.L 31537 620 803) (ReadZero.L 31555 756 0) (ReadZero.L 31584 762 683) (ReadZero.L 342616 764 554));
 (Stage (ReadZero.L 31594 620 804) (ReadZero.L 31613 756 1) (ReadZero.L 31642 762 685) (ReadZero.L 342606 764 556));
 (Stage (ReadZero.L 31653 620 805) (ReadZero.L 31672 756 2) (ReadZero.L 31701 762 687) (ReadZero.L 342431 764 558));
 (Stage (ReadZero.L 31712 620 806) (ReadZero.L 31731 756 3) (ReadZero.L 31760 762 689) (ReadZero.L 342313 764 560));
 (Stage (ReadZero.L 31770 620 807) (ReadZero.L 31789 756 4) (ReadZero.L 31818 762 691) (ReadZero.L 342228 764 562));
 (Stage (ReadZero.L 31828 620 808) (ReadZero.L 31847 756 5) (ReadZero.L 31876 762 693) (ReadZero.L 342181 764 564));
 (Stage (ReadZero.L 31886 620 809) (ReadZero.L 31905 756 6) (ReadZero.L 31934 762 695) (ReadZero.L 342170 764 566));
 (Stage (ReadZero.L 31944 620 810) (ReadZero.L 31962 756 7) (ReadZero.L 31992 762 697) (ReadZero.L 342154 764 568));
 (Stage (ReadZero.L 32001 620 811) (ReadZero.L 32019 756 8) (ReadZero.L 32048 762 699) (ReadZero.L 341908 764 570));
 (Stage (ReadZero.L 32057 620 812) (ReadZero.L 32075 756 9) (ReadZero.L 32104 762 701) (ReadZero.L 341833 764 572));
 (Stage (ReadZero.L 32115 620 813) (ReadZero.L 32133 756 10) (ReadZero.L 32162 762 703) (ReadZero.L 341743 764 574));
 (Stage (ReadZero.L 32172 620 814) (ReadZero.L 32190 756 11) (ReadZero.L 32219 762 705) (ReadZero.L 341719 764 576));
 (Stage (ReadZero.L 32229 620 815) (ReadZero.L 32247 756 12) (ReadZero.L 32276 762 707) (ReadZero.L 341706 764 578));
 (Stage (ReadZero.L 32286 620 816) (ReadZero.L 32304 756 13) (ReadZero.L 32333 762 709) (ReadZero.L 341468 764 580));
 (Stage (ReadZero.L 32342 620 817) (ReadZero.L 32360 756 14) (ReadZero.L 32389 762 711) (ReadZero.L 341411 764 582));
 (Stage (ReadZero.L 32399 620 818) (ReadZero.L 32417 756 15) (ReadZero.L 32446 762 713) (ReadZero.L 341314 764 584))].
Definition item i := nth i stages (hd (Stage (ReadZero.L 31537 620 803) (ReadZero.L 31555 756 0) (ReadZero.L 31584 762 683) (ReadZero.L 342616 764 554)) stages).
Definition pages:=[620;752;753;756;762;764;853;854]%nat.
Definition test f i :=
 let a:=item i in let w:=root (StqFastTypeQBStdWrite.ports i) in
 shape_b f (enable a) 1 && shape_b f w 165 &&
 wired f (result a) (op (enable a)) (op w) (B165.expr (current i)) &&
 good_bus f (bus a) && wired f (dst a) (node 2) (B165.expr (bus a)) (RV.lit 165 0) &&
 ff_b f (cell127 i) (dst a).
Lemma checked : let f:=cache pages in forallb (test f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i : (i<16)%nat ->
 let a:=item i in let w:=root (StqFastTypeQBStdWrite.ports i) in
 atwidth (enable a) 1 /\ atwidth w 165 /\
 drives (result a) 165 (VExprCond (op (enable a)) (op w) (B165.expr (current i))) /\
 B165.valid (bus a) /\ drives (dst a) 165 (VExprCond (node 2) (B165.expr (bus a)) (RV.lit 165 0)) /\
 let l:=cell127 i in
 Capture.ff 1 (Tap (id l) 1 None (ReadZero.page l) (idx l)) (t (dst a) 165 127).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 unfold test in X. cbv zeta in X. rewrite !andb_true_iff in X.
 destruct X as [[[[[A B] C] D] E] F].
 apply StqFastTypeQBStdCond.mux in C,E.
 refine (conj (size_ok _ _ _ A) (conj (size_ok _ _ _ B) (conj C (conj (bus_ok _ _ D) (conj E _))))).
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ F)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
End StqFastTypeQBStdWire.
