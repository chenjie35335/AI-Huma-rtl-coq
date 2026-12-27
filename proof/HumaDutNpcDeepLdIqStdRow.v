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
Module NpcDeepLdIqStdRow.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCond StqFastTypeQBStdWire.

Definition cell i:=loc (entry i) 3.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?1) && same e (RV.resize 1 (tap_expr 1 (t m 165 126)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 1 true None
  (RV.resize 1 (tap_expr 1 (t m 165 126)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [853;854]%nat in forallb (connection f) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<16)%nat ->
 let l:=cell i in Capture.ff 1 (Tap (id l) 1 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 126).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 16 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<16)%nat -> B165.field (current i) 126 1 =
 Some (Some (Tap (id (cell i)) 1 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

Lemma present d st i : observed d st -> (i<16)%nat ->
 Z.testbit (B165.val st (current i)) 126 = Z.testbit (word st (id (cell i))) 0.
Proof.
 intros H I. destruct (row _ I) as [[X W] _].
 change (Z.testbit (B165.val st (current i)) (0+126) = Z.testbit (word st (id (cell i))) 0).
 rewrite <- (PclenFifoBus.cut _ 126 1 0 ltac:(lia) ltac:(lia)).
 rewrite (B165.slice _ _ (current i) 126 1 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (old _ I)). reflexivity.
Qed.
Lemma edge start env s j i :
 DutTrace.legal start env s (S j) -> (i<16)%nat ->
 let st:=fst (s j) in
 data (fst (s (S j))) (current i) 126 ->
 MatchDecodeBus.powered (env j)=true /\
 (if StqFastTypeQBStdEdge.update st i then hit st (StqFastTypeQBStdWrite.ports i) 126
 else data st (current i) 126).
Proof.
 intros L I st. destruct (wires i I) as (E&W&D&V&F&_).
 destruct (Frame.at_edge _ _ _ _ L) as [e H]. unfold data. rewrite (present _ _ _ H I).
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 set (x:=item i) in *.
 assert (A:word (fst (s (S j))) (id (cell i))=StqWrite.cut (word st (id (dst x))) 126 1)
   by exact (Capture.capture _ _ _ G U _ _ _ (capture _ I)).
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [L0 P0]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ L0 P0 F ltac:(lia) (B165.evaluate d st _ L0 V)) as M.

 rewrite A,M,(PclenFifoBus.cut _ 126 1 0 ltac:(lia) ltac:(lia)).
 destruct (MatchDecodeBus.powered _);[|rewrite Z.bits_0;discriminate].
 intros P. split;[reflexivity|].
 pose proof (B165.slice d st (bus x) 70 95 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1.
 change (StqWrite.cut (B165.val st (bus x)) 70 95= StqWrite.cut (word st (id (result x))) 70 95) in D1.
 change (Z.testbit (B165.val st (bus x)) (56+70)=true) in P.
 rewrite <- (PclenFifoBus.cut _ 70 95 56 ltac:(lia) ltac:(lia)),D1,
    (PclenFifoBus.cut _ 70 95 56 ltac:(lia) ltac:(lia)) in P.
 destruct (row _ I) as [[X N0] _].
 pose proof (B165.evaluate d st _ L0 X) as T. rewrite N0 in T.
 rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st L0 _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ L0 _ _ _ E) (PhysicalPc.get d st L0 _ _ _ _ W) T)) in P.
 unfold StqFastTypeQBStdEdge.update. fold x. fold st in P.
 destruct (flag st (id (enable x)));exact P.
Qed.
End NpcDeepLdIqStdRow.
