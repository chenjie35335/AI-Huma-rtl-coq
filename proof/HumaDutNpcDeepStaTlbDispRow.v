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
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond
 HumaDutStqFastTypeAmoWrite HumaDutStqFastTypeAmoWire.

From Huma Require Import HumaDutStqFastTypeAmoEdge.

From Huma Require Import HumaDutStqFastTypeQBWidthGate HumaDutPclenFifoBus.
Module NpcDeepStaTlbDispRow.
Import StqFastTypeAmoSlots StqFastTypeAmoCond StqFastTypeAmoWire.
Definition cell i:=loc (entry i) 10.
Definition ff_b (f:lookup_fn) l m :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w true None e) =>
    (k=?id l) && (w=?32) && same e (RV.resize 32 (tap_expr 32 (t m 165 75)))
 | _=>false end.
Lemma ff_ok ps l m : ff_b (cache ps) l m=true ->
 row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) 32 true None
  (RV.resize 32 (tap_expr 32 (t m 165 75)))).
Proof.
 unfold ff_b. rewrite cache_ok. destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] A]. now rewrite (same_ok _ _ A).
Qed.

Local Definition connection f i := ff_b f (cell i) (dst (item i)).
Lemma checked : let f:=cache [852;853]%nat in forallb (connection f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma capture i : (i<64)%nat ->
 let l:=cell i in Capture.ff 32 (Tap (id l) 32 None (ReadZero.page l) (idx l)) (t (dst (item i)) 165 75).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 destruct (wires _ I) as (_&_&_&_&E&_).
 unfold connection in X.
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ X)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
Lemma old i : (i<64)%nat -> B165.field (current i) 75 32 =
 Some (Some (Tap (id (cell i)) 32 None (ReadZero.page (cell i)) (idx (cell i)))).
Proof. intro I. reflexivity. Qed.

Lemma present d st i r : observed d st -> (i<64)%nat -> 0<=r<32 ->
 Z.testbit (B165.val st (current i)) (75+r) = Z.testbit (word st (id (cell i))) r.
Proof.
 intros H I N. destruct (row _ I) as [[X W] _].
 rewrite Z.add_comm, <- (PclenFifoBus.cut _ 75 32 _ ltac:(lia) N).
 rewrite (B165.slice _ _ (current i) 75 32 _ H X ltac:(lia) ltac:(lia) ltac:(lia) (old _ I)). reflexivity.
Qed.
Lemma and_iff_r (P:Prop) : (true=true /\ P) <-> P.
Proof. intuition. Qed.
Lemma edge start env s j i r :
 DutTrace.legal start env s (S j) -> (i<64)%nat -> 0<=r<32 ->
 let st:=fst (s j) in
 data (fst (s (S j))) (current i) (75+r) <->
 MatchDecodeBus.powered (env j)=true /\
 (if StqFastTypeAmoEdge.update st i then hit st (StqFastTypeAmoWrite.ports i) (75+r)
 else data st (current i) (75+r)).
Proof.
 intros L I N st. destruct (wires i I) as (E&W&D&V&F&_).
 destruct (Frame.at_edge _ _ _ _ L) as [e H]. unfold data. rewrite (present _ _ _ r H I N).
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 set (x:=item i) in *.
 assert (A:word (fst (s (S j))) (id (cell i))=StqWrite.cut (word st (id (dst x))) (75) (32)).
 { exact (Capture.capture _ _ _ G U _ _ _ (capture _ I)). }
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [L0 P]].
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ L0 P F ltac:(lia) (B165.evaluate d st _ L0 V)) as M.
 rewrite A,M,(PclenFifoBus.cut _ (75) (32) r ltac:(lia) N),Z.add_comm.
 destruct (MatchDecodeBus.powered _);[rewrite and_iff_r by reflexivity|rewrite Z.bits_0;intuition discriminate].
 assert (B:Z.testbit (B165.val st (bus x)) (75+r)=Z.testbit (word st (id (result x))) (75+r)).
 { pose proof (B165.slice d st (bus x) 70 95 _ L0 V ltac:(lia) ltac:(lia) ltac:(cbn;lia) eq_refl) as D1.
   change (StqWrite.cut (B165.val st (bus x)) 70 95= StqWrite.cut (word st (id (result x))) 70 95) in D1.
   replace (75+r) with (5+r+70) by lia.
   rewrite <- ! (PclenFifoBus.cut _ 70 95 (5+r) ltac:(lia) ltac:(lia)),D1;reflexivity. }
 destruct (row _ I) as [[X N0] _].
 pose proof (B165.evaluate d st _ L0 X) as T. rewrite N0 in T.
 rewrite B,(MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st L0 _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ L0 _ _ _ E) (PhysicalPc.get d st L0 _ _ _ _ W) T)).
 unfold StqFastTypeAmoEdge.update. fold x. fold st. destruct (flag st (id (enable x)));reflexivity.
Qed.
End NpcDeepStaTlbDispRow.
