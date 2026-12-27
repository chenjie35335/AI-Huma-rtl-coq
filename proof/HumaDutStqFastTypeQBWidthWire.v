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
From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoBus.

Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond
 HumaDutStqFastTypeAmoWire.

From Huma Require Import HumaDutStqFastTypeAmoIssue.
Module StqFastTypeQBWidthWire.
Import StqFastTypeAmoSlots StqFastTypeAmoCond StqFastTypeAmoWire.
Definition cell i:=loc (entry i) 8.
Definition incoming i:=235511+35*Z.of_nat i.
Lemma incoming_ff i : (i<8)%nat -> MatchPipeEdge.r_ff 3 (incoming i) i 97.
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?3) && same e (RV.resize 3 (tap_expr 3 (t m 165 114)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 3 true None
  (RV.resize 3 (tap_expr 3 (t m 165 114)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [852;853]%nat in forallb (connection f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<64)%nat ->
 let l:=cell i in Capture.ff 3 (Tap (id l) 3 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 114).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<64)%nat -> B165.field (current i) 114 3 =
 Some (Some (Tap (id (cell i)) 3 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.
Definition direct b k:=match B165.field b 114 3 with
 | Some (Some t)=>match offset t with None=>key t=?k | _=>false end
 | _=>false end.
Lemma arriving i : (i<8)%nat -> direct (compact i) (incoming i)=true.
Proof. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma whole i : (i<4)%nat -> exists t,B165.field (fresh i) 0 123=Some (Some t) /\ offset t=Some 0 /\ key t=source i.
Proof. do 4 (destruct i;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.
End StqFastTypeQBWidthWire.
