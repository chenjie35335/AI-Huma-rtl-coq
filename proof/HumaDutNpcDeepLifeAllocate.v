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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutRobDonePhysical HumaDutRobDoneIndex HumaDutNpcNextDispatch HumaDutNpcNextExpect.
From Huma Require Import HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue HumaDutWbRobOrigin HumaDutSqNextDispatch HumaDutSqNextAlloc HumaDutSqNextUpdate HumaDutMatchMux HumaDutNpcNextLife.
Module NpcDeepLifeAllocate.
Import NpcDeepLifeWindow NpcNextDispatch.
Lemma enabled init env s q : DutTrace.legal init env s q ->
 running env s q -> SqNextUpdate.running (fst(s q))=true.
Proof.
 intros L [R _]. destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H D]].
 rewrite R in D. pose proof (proj2 (Retire.reset_path _ _ true H D)) as T.
 unfold SqNextUpdate.running, flag,word. rewrite T. reflexivity.
Qed.
Lemma allocate init env s t n m :
 DutTrace.legal init env s (S t) -> (n<128)%nat ->
 running env s t -> WbRobEnqueue.targets (fst(s t)) n m ->
 NpcDeepLifeGiven.branch (fst(s t)) m ->
 waiting (fst(s(S t))) n=true.
Proof.
 intros L N R V E. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [Z C].
 apply (NpcNextDispatch.allocate _ _ _ _ _ L N Z).
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
 change (ty (fst(s(S t))) n = SqNextUpdate.next (fst(s t)) (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty (fst(s t)) n mod 32)) in Y.
 rewrite Y. unfold SqNextUpdate.next.
 rewrite (enabled _ _ _ _ P R),(NpcNextLife.fire _ _ N),Z,(proj1 (SqNextDispatch.decoded _ _ _ _ H B I)).
 unfold SqNextDispatch.packet_kind. unfold WbRobOrigin.choice in C.
 change (MatchMux.chosen (fst(s t)) (SqNextDispatch.bank (n mod 8))=Some (WbRobEnqueue.lane m)) in C.
 rewrite C. exact E.
Qed.
End NpcDeepLifeAllocate.
