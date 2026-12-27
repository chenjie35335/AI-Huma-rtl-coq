From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdCond
 HumaDutStqFastTypeQBStdWrite HumaDutStqFastTypeQBStdWire.

From Huma Require Import HumaDutStqFastTypeQBStdEdge.

From Huma Require Import HumaDutStqFastTypeQBDGate HumaDutPclenFifoBus.
Module StqFastTypeQBDRow.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCond StqFastTypeQBStdWire.
Definition cell i:=loc (entry i) 14.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?5) && same e (RV.resize 5 (tap_expr 5 (t m 165 0)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 5 true None
  (RV.resize 5 (tap_expr 5 (t m 165 0)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 5 (Tap (id l) 5 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 0).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 0 5 =
 Some (Some (Tap (id (cell i)) 5 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

Module Sq.
Definition cell i:=loc (entry i) 28.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?6) && same e (RV.resize 6 (tap_expr 6 (t m 165 13)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 6 true None
  (RV.resize 6 (tap_expr 6 (t m 165 13)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 6 (Tap (id l) 6 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 13).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 13 6 =
 Some (Some (Tap (id (cell i)) 6 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

End Sq.
Module Rob.
Definition cell i:=loc (entry i) 16.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?7) && same e (RV.resize 7 (tap_expr 7 (t m 165 19)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 7 true None
  (RV.resize 7 (tap_expr 7 (t m 165 19)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 7 (Tap (id l) 7 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 19).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 19 7 =
 Some (Some (Tap (id (cell i)) 7 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

End Rob.
Module Tag.
Definition cell i:=loc (entry i) 24.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?7) && same e (RV.resize 7 (tap_expr 7 (t m 165 144)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 7 true None
  (RV.resize 7 (tap_expr 7 (t m 165 144)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 7 (Tap (id l) 7 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 144).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 144 7 =
 Some (Some (Tap (id (cell i)) 7 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

End Tag.
Module Use.
Definition cell i:=loc (entry i) 21.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?1) && same e (RV.resize 1 (tap_expr 1 (t m 165 124)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 1 true None
  (RV.resize 1 (tap_expr 1 (t m 165 124)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 1 (Tap (id l) 1 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 124).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 124 1 =
 Some (Some (Tap (id (cell i)) 1 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

End Use.
Inductive attr:=Operand|Used|Kind|Slot|RobId.
Definition base a:=match a with Operand=>144|Used=>124 | Kind=>0|Slot=>13|RobId=>19 end.
Definition width a:=match a with Operand=>7|Used=>1 | Kind=>5|Slot=>6|RobId=>7 end.
Definition regid a i:=match a with Operand=>Tag.cell i|Used=>Use.cell i | Kind=>cell i|Slot=>Sq.cell i|RobId=>Rob.cell i end.
Definition probe a r:=base a+r.
Lemma present d st a i r : observed d st -> (i<16)%nat -> 0<=r<width a ->
 Z.testbit (B165.val st (current i)) (probe a r) = Z.testbit (word st (id (regid a i))) r.
Proof.
 intros H I N. destruct (row _ I) as [[X W] _].
 unfold probe. rewrite Z.add_comm, <- (PclenFifoBus.cut _ (base a) (width a) _ ltac:(destruct a;cbn;lia) N).
 destruct a;cbn [base width regid].
 - rewrite (B165.slice _ _ (current i) 144 7 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (Tag.old _ I)). reflexivity.
 - rewrite (B165.slice _ _ (current i) 124 1 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (Use.old _ I)). reflexivity.
 - rewrite (B165.slice _ _ (current i) 0 5 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (old _ I)). reflexivity.
 - rewrite (B165.slice _ _ (current i) 13 6 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (Sq.old _ I)). reflexivity.
 - rewrite (B165.slice _ _ (current i) 19 7 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (Rob.old _ I)). reflexivity.
Qed.
Lemma and_iff_r (P:Prop) : (true=true /\ P) <-> P.
Proof. intuition. Qed.
Lemma edge start env s j a i r :
 DutTrace.legal start env s (S j) -> (i<16)%nat -> 0<=r<width a ->
 let st:=fst (s j) in
 data (fst (s (S j))) (current i) (probe a r) <->
 MatchDecodeBus.powered (env j)=true /\
 (if StqFastTypeQBStdEdge.update st i then hit st (StqFastTypeQBStdWrite.ports i) (probe a r)
 else data st (current i) (probe a r)).
Proof.
 intros L I N st. destruct (wires i I) as (E&W&D&V&F&_).
 destruct (Frame.at_edge _ _ _ _ L) as [e H]. unfold data. rewrite (present _ _ _ _ r H I N).
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 set (x:=item i) in *.
 assert (A:word (fst (s (S j))) (id (regid a i))=StqWrite.cut (word st (id (dst x))) (base a) (width a)).
 { destruct a;[exact (Capture.capture _ _ _ G U _ _ _ (Tag.capture _ I))|
             exact (Capture.capture _ _ _ G U _ _ _ (Use.capture _ I))|
             exact (Capture.capture _ _ _ G U _ _ _ (capture _ I))|
             exact (Capture.capture _ _ _ G U _ _ _ (Sq.capture _ I))|
             exact (Capture.capture _ _ _ G U _ _ _ (Rob.capture _ I))]. }
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [L0 P]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ L0 P F ltac:(lia) (B165.evaluate d st _ L0 V)) as M.
 rewrite A,M,(PclenFifoBus.cut _ (base a) (width a) r ltac:(destruct a;cbn;lia) N),Z.add_comm.
 destruct (MatchDecodeBus.powered _);[rewrite and_iff_r by reflexivity|rewrite Z.bits_0;intuition discriminate].
 assert (B:Z.testbit (B165.val st (bus x)) (base a+r)=Z.testbit (word st (id (result x))) (base a+r)).
 { destruct a;cbn [base width] in *.
   1: { pose proof (B165.slice d st (bus x) 70 95 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1.
     change (StqWrite.cut (B165.val st (bus x)) 70 95= StqWrite.cut (word st (id (result x))) 70 95) in D1.
     replace (144+r) with (74+r+70) by lia.
     rewrite <- ! (PclenFifoBus.cut _ 70 95 (74+r) ltac:(lia) ltac:(lia)),D1;reflexivity.
   }
   1: { pose proof (B165.slice d st (bus x) 70 95 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1.
     change (StqWrite.cut (B165.val st (bus x)) 70 95= StqWrite.cut (word st (id (result x))) 70 95) in D1.
     replace (124+r) with (54+r+70) by lia.
     rewrite <- ! (PclenFifoBus.cut _ 70 95 (54+r) ltac:(lia) ltac:(lia)),D1;reflexivity.
   }
   all: pose proof (B165.slice d st (bus x) 0 38 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1;
     change (StqWrite.cut (B165.val st (bus x)) 0 38= StqWrite.cut (word st (id (result x))) 0 38) in D1;
     match goal with |- Z.testbit _ ?r1 = _ => replace r1 with (r1+0) by lia; rewrite <- ! (PclenFifoBus.cut _ 0 38 r1 ltac:(lia) ltac:(lia)),D1;reflexivity end. }
 destruct (row _ I) as [[X N0] _].
 pose proof (B165.evaluate d st _ L0 X) as T. rewrite N0 in T.
 rewrite B,(MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st L0 _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ L0 _ _ _ E) (PhysicalPc.get d st L0 _ _ _ _ W) T)).
 unfold StqFastTypeQBStdEdge.update. fold x. fold st. destruct (flag st (id (enable x)));reflexivity.
Qed.
End StqFastTypeQBDRow.
