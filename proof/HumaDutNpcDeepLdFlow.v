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
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdControl HumaDutNpcDeepLdAg.
Module NpcDeepLdFlow.
Import NpcDeepLdKeep NpcDeepLdFlush NpcDeepLdWindow NpcDeepLdState NpcDeepLdAg NpcDeepLdControl.
Local Opaque NpcDeepLdGate.route.
Definition occupied st q := ExLoadAgUpdate.accepted st q=true -> busy st q=true.
Definition response st q := writing st q=true -> sent st q=true.
Definition delivery st q := selected st q -> sent st q=true.
Definition vacancy st q := LdOwnerUpdate.allocated st q=true -> busy st q=false.
Definition local (s:nat->IFF) j :=
 forall t,(0<t<j)%nat -> let st:=fst(s t) in let after:=fst(s(S t)) in
 forall q,0<=q<64 -> owned st after q /\ occupied st q /\ response st q /\ delivery st q.
Lemma quiet init env s t q : DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in let after:=fst(s(S t)) in
 response st q -> busy after q=true -> sent st q=false -> ExLoadAgUpdate.accepted st q=false ->
 state after q = if LdOwnerUpdate.allocated st q then 1 else state st q.
Proof.
 intros L Q st after B A T C.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 assert (F:state st q=0 \/ state st q=1).
 { unfold sent,busy in T. rewrite andb_false_iff,!negb_false_iff,!Z.eqb_eq in T. exact T. }
 assert (X:0<=state st q<2) by lia.
 assert (Y:writing st q=false) by (destruct (writing st q) eqn:G;[rewrite (B G) in T;discriminate|reflexivity]).
 destruct (stable d st q H R Q X Y C) as (P&E).
 assert (U:replay st q=false).
 { destruct (replay st q) eqn:G;[|reflexivity].
   pose proof (proj1 (replayed d st H q Q G)) as D. unfold state in X. lia. }
 pose proof (proj2 (step _ _ _ _ _ L Q A)) as D.
 change (state after q=word st (ReadZero.id (NpcDeepLdGate.incoming q))) in D.
 rewrite (forward d st H _ Q) in D. unfold value_in in D.
 rewrite U,(proj2 (proj2 (alive_reset d st H _ Q))),P,E in D.
 destruct (killed st q);[|exact D].
 unfold busy in A. unfold state in D. rewrite D in A. discriminate.
Qed.
Lemma keeps init env s t q : DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in let after:=fst(s(S t)) in
 occupied st q -> response st q -> retains st after q.
Proof.
 intros L Q st after O B A N.
 destruct (busy st q) eqn:Y;[reflexivity|].
 assert (C:ExLoadAgUpdate.accepted st q=false) by
  (destruct (ExLoadAgUpdate.accepted st q) eqn:F;[rewrite (O F) in Y;discriminate|reflexivity]).
 assert (T:sent st q=false) by (unfold sent;now rewrite Y).
 pose proof (quiet _ _ _ _ _ L Q B A T C) as D. fold st after in D. rewrite N in D.
 unfold state in D. unfold st,after,busy in *. congruence.
Qed.
Theorem controls init env s j : DutTrace.legal init env s j -> local s j -> NpcDeepLdControl.local s j.
Proof.
 intros L H q Q. split.
 - intros t T st after.
   pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
   destruct (H t T q Q) as (A&B&C&_).
   exact (conj (keeps _ _ _ _ _ P Q B C) (conj (clear _ _ _ _ _ P Q) A)).
 - intros t T U. destruct (H t T q Q) as (_&_&_&D). exact (proj1 (andb_prop _ _ (D U))).
Qed.
End NpcDeepLdFlow.
