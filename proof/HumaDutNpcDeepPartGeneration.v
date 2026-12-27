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
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutNpcDeepPartMux HumaDutStq
 HumaDutRobDonePhysical HumaDutPriority HumaDutNpc HumaDutNpcDeepJointAlive HumaDutSqNextReplay
 HumaDutNpcNextLife HumaDutSqNextEntries.
Module NpcDeepPartGeneration.
Import NpcNextDispatch NpcNextExpect WbRobRetained SqNextSensors.
Definition same s m n q :=
 exists k, LdOwnerHistory.latest s m q=Some k /\ unallocated s (S k) m n.
Lemma incompatible init env s m n q : DutTrace.legal init env s m -> (n<128)%nat ->
 0<=q<64 -> LdOwnerRead.index (fst(s m)) q=Z.of_nat n ->
 same s m n q -> control (ty (fst(s m)) n)=true -> False.
Proof.
 intros L N Q T (k&R&A) C.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (D:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (proj1 (LdOwnerHistory.most_recent _ _ _ _) R)) as K.
 pose proof (NpcDeepJointIsolation.backwards _ _ _ _ _ (S k) L N K A C) as Y.
 assert (I:(8*(n/8)+n mod 8=n)%nat) by (symmetry;apply Nat.div_mod;lia).
 rewrite <-I in T at 1.
 destruct (LdOwnerUnique.coallocated _ _ _ _ _ _ _ _ L Q B D R T) as [F G].
 unfold ty in Y.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L K) as J.
 destruct (SqNextUpdate.running (fst(s k))) eqn:X.
 - rewrite (proj1 (SqNextDispatch.allocated _ _ _ _ _ _ J B D X F)) in Y.
   destruct G as [G|G];rewrite G in Y;discriminate.
 - rewrite (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ J B D)) in Y.
   unfold SqNextUpdate.next in Y. rewrite X in Y. discriminate.
Qed.
Definition fresh (s:nat->IFF) j n :=
 forall m,(0<m<j)%nat -> unallocated s m j n ->
 (forall p,(m<=p<j)%nat -> NpcNextPending.misses (fst(s p)) n) ->
 NpcNextOrigin.origin s m n<>None ->
 let st:=fst(s m) in
 forall r q, In r SqNextSensors.ports -> LdOwnerLive.routes st r q ->
 StqWrite.flag_of st (issued r)=true -> StqWrite.flag_of st (grant r)=true ->
 0<=q<64 -> LdOwnerRead.index st q=Z.of_nat n -> same s m n q.
Theorem reduce init env s j i :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let n:=RobPhysical.index old i in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
 NpcDeepJointAlive.windows env s j -> fresh s j n -> NpcDeepJointIsolation.partial s j n.
Proof.
 intros L old n E C W A.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ D]]].
 pose proof (proj1 (D i ltac:(lia))) as N. fold n in N.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (NpcDeepPartLoad.reduce _ _ _ _ _ P N).
 intros m M U Y Z F.
 assert (B:(0<m)%nat) by (destruct m;[contradiction Z;reflexivity|lia]).
 pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U m ltac:(lia)) as R.
 pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as K.
 change (Npc.ty old i = fst (SqNextReplay.replay s j (n mod 8) (n/8))) in K.
 rewrite (SqNextReplay.history _ _ _ _ (n mod 8) (n/8) P
   ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;[lia|exact N])) in K.
 change (Npc.ty old i = ty old n) in K.
 change (control (Npc.ty old i) = true) in C. rewrite K in C.
 pose proof (NpcDeepJointIsolation.backwards _ _ _ _ _ m P N ltac:(lia) U C) as T.
 pose proof (prefix _ _ _ _ m P ltac:(lia)) as J.
 destruct (NpcDeepPartSource.source _ _ _ _ _ J F) as [(r&q&I&X&V&G&Q&H)|S0].
 - exact (incompatible _ _ _ _ _ _ J N Q H (A m ltac:(lia) U Y Z r q I X V G Q H) T).
 - exact (NpcDeepPartMux.source _ _ _ _ _ J B (W m ltac:(lia) R)
     (NpcDeepJointSilent.exact_type _ _ T) S0).
Qed.
End NpcDeepPartGeneration.
