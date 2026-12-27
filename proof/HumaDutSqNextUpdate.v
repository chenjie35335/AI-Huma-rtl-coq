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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
Module SqNextUpdate.
Definition running st := flag st PhysicalGuard.running.
Definition fire st t := flag_of st (fresh t).
Definition packet st t := word st (id (payload t)).
Definition drive st t u :=
 if running st then if fire st t then packet st t else pack st (old u t) else 0.
Lemma reset start env snapshots j : DutTrace.legal start env snapshots j ->
 let st := fst (snapshots j) in exists d, observed d st /\ PhysicalGuard.read d st 2 (running st).
Proof.
 intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
 exists d. split;[exact H|]. destruct (B _ _ _ Retire.reset_row) as [z [W Z]].
 change (0<=z<2) in W. change (sfind 2 (env j)=value 1 z) in Z.
 assert (R : rd d st 2 = value 1 (Z.b2z (z =? 1))).
 { assert (z=0 \/ z=1) as [P|P] by lia;rewrite P in Z |- *;exact (eq_trans (A _ _ _ Retire.reset_row) Z). }
 pose proof (Retire.reset_path d st _ H R) as M.
 unfold running,flag,word. rewrite (proj2 M). destruct (z =? 1);exact R.
Qed.
Lemma vector d st b l :
 observed d st -> PhysicalGuard.read d st 2 (running st) -> (b<8)%nat -> (l<16)%nat ->
 let t := route b l in word st (id (result146 t)) = drive st t (start b l).
Proof.
 intros H R B L t. pose proof (SqNextValid.valid b l B L) as T.
 unfold inspect in T. cbv zeta in T. fold t in T. rewrite !andb_true_iff in T.
 destruct T as [[[[[[[P F] Q] M] N] _] _] _].
 pose proof (proj2 (SqNextValid.evaluate d st _ _ H P)) as Y.
 pose proof (StqWrite.full d st H (payload t) 146 ltac:(lia) (proj2 (found _ _ _ Q))) as X.
 pose proof (StqWrite.flagbit d st H (fresh t) (proj2 (found _ _ _ F))) as G.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ _ (muxed _ _ _ _ M) ltac:(lia) G X Y) as A.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ 0 (muxed _ _ _ _ N) ltac:(lia) R A
   (conj (A:=0<=0<2^146) ltac:(lia) eq_refl)) as Z.
 exact (Stq.result _ _ H _ _ _ _ (muxed _ _ _ _ N) (proj2 Z)).
Qed.
Lemma update d st after t k o w x :
 observed d st -> DutEdge.updates d st after ->
 0<w -> 0<=o -> o+w<=146 ->
 latch cache t k o w = true -> member (row_at cells) (result146 t) 146 ->
 word st (id (result146 t)) = x -> word after k = cut x o w.
Proof.
 intros H U W O B V T X.
 destruct (fragment d st H _ _ _ _ W O B ltac:(lia) T) as [N E].
 pose proof (resize_same d st _ _ _ W N E) as R.
 pose proof (U _ _ _ (held _ _ _ _ V) eq_refl eq_refl _ R) as M.
 cbn [RV.lhs] in M. unfold word. rewrite M. unfold grab. now rewrite X.
Qed.
Lemma fields st t u :
 cut (pack st (old u t)) 0 5 = word st (u+15) mod 32 /\
 cut (pack st (old u t)) 5 1 = cut (word st (id (ev6 t))) 0 1 /\
 cut (pack st (old u t)) 114 32 = word st (id (held32 t)) mod 2^32.
Proof.
 cbn [old StqPack.size pack].
 repeat (rewrite cut_split by lia; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
 repeat rewrite cut_zero by lia. repeat split;reflexivity.
Qed.
Definition next st t o w fallback :=
 if running st then if fire st t then cut (packet st t) o w else fallback else 0.
Theorem on_trace start0 env snapshots j b l :
 DutTrace.legal start0 env snapshots (S j) -> (b<8)%nat -> (l<16)%nat ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 let t := route b l in let u := start b l in
 word after (u+15) = next st t 0 5 (word st (u+15) mod 32) /\
 word after (u+7) = next st t 5 1 (cut (word st (id (ev6 t))) 0 1) /\
 word after (u+5) = next st t 114 32 (word st (id (held32 t)) mod 2^32).
Proof.
 intros L B I st after t u. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' R]].
 pose proof (vector d' st b l H' R B I) as X.
 pose proof (SqNextValid.valid b l B I) as T.
 unfold inspect in T. cbv zeta in T. fold t u in T. rewrite !andb_true_iff in T.
 destruct T as [[[[_ M] A] C] D].
 assert (P:member (row_at cells) (result146 t) 146).
 { unfold member. pose proof (muxed _ _ _ _ M) as E. unfold drives in E. rewrite E;split;reflexivity. }
 rewrite (update d st after t (u+15) 0 5 _ H U ltac:(lia) ltac:(lia) ltac:(lia) A P X),
  (update d st after t (u+7) 5 1 _ H U ltac:(lia) ltac:(lia) ltac:(lia) C P X),
  (update d st after t (u+5) 114 32 _ H U ltac:(lia) ltac:(lia) ltac:(lia) D P X).
 unfold next,drive. fold t u. destruct (running st);[destruct (fire st t)|];
  try (repeat split;reflexivity). apply fields.
Qed.
End SqNextUpdate.
