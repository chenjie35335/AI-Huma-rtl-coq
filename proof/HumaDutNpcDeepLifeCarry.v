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
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeAllocate HumaDutNpcNextPending HumaDutNpcDeepProtect HumaDutWbRobCapture HumaDutNpcNextCarry.
Module NpcDeepLifeCarry.
Import NpcDeepLifeWindow NpcDeepLifeWait NpcNextDispatch WbRobRetained.
Definition clear st n := NpcNextPending.misses st n /\ NpcDeepProtect.store_silent st n.
Definition orderly (s:nat->IFF) t k n := forall q,(t<q<k)%nat ->
 survives (fst(s q)) n /\ ((S q<k)%nat -> clear (fst(s q)) n).
Lemma step init env s q n :
 DutTrace.legal init env s (S q) -> (n<128)%nat ->
 running env s q -> WbRobEdge.replaced (fst(s q)) n=false ->
 waiting (fst(s q)) n=true -> clear (fst(s q)) n ->
 waiting (fst(s(S q))) n=true.
Proof.
 intros L N R X W [[T F] S0].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as V.
 unfold waiting. rewrite V. fold (SqNextUpdate.running (fst(s q))).
 fold (WbRobEdge.replaced (fst(s q)) n).
 rewrite (NpcDeepLifeAllocate.enabled _ _ _ _ P R),X.
 exact (NpcNextCarry.carry _ _ H _ N W (NpcDeepProtect.quiet _ _ _ H N F T S0)).
Qed.
Theorem segment init env s t k n m :
 DutTrace.legal init env s (S k) -> (t<k)%nat -> (n<128)%nat ->
 WbRobEnqueue.targets (fst(s t)) n m -> NpcDeepLifeGiven.branch (fst(s t)) m ->
 (forall q,(t<=q<k)%nat -> running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 orderly s t k n -> unallocated s (S t) (S k) n.
Proof.
 intros L T N V E R K A.
 assert (D:forall q,(t<q<=k)%nat ->
   RobRecover.live (fst(s q)) n /\ ((q<k)%nat -> waiting (fst(s q)) n=true)).
 { induction q as [|q IH];intros Q;[lia|].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as P.
   destruct (Nat.eq_dec t q) as [->|B].
   - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
     split;[exact (inserted _ _ _ _ _ P (R q ltac:(lia)) N (proj1 (WbRobEnqueue.selected _ _ _ _ H N V)))|].
     intros _. exact (NpcDeepLifeAllocate.allocate _ _ _ _ _ _ P N (R q ltac:(lia)) V E).
   - destruct (IH ltac:(lia)) as [G W]. specialize (W ltac:(lia)).
     destruct (A q ltac:(lia)) as [U C].
     split.
     + refine (advance _ _ _ _ _ P (R q ltac:(lia)) G (retained _ _ _ _ _ P (R q ltac:(lia)) _ U _)).
       * destruct (Nat.eq_dec (S q) k) as [->|D];[exact K|exact (proj1 (R (S q) ltac:(lia)))].
       * unfold waiting in W. intros X. rewrite X in W. discriminate.
     + intro Y. exact (step _ _ _ _ _ P N (R q ltac:(lia))
         (occupied _ _ _ _ _ P ltac:(lia) G N) W (C Y)). }
 intros q Q. exact (occupied _ _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) ltac:(lia) (proj1 (D q ltac:(lia))) N).
Qed.
End NpcDeepLifeCarry.
