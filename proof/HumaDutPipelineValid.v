From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue HumaDutFrontPacket HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.
From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank HumaDutSqCursor.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbCompare NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgeMatch
 HumaDutNpcDeepJalIbAgeDepth HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbAgeReduce
 HumaDutStqFastTypeQBPack HumaDutPipelineOrigin.
Module PipelineValid.
Import NpcDeepJalIbAgeMatch NpcDeepJalIbAgePush NpcDeepJalIbAgeReduce.
Lemma hit_in st xs j : (j<List.length xs)%nat -> active st (lookup xs j)=true ->
 In (Z.of_nat j) (chosen st xs).
Proof.
 induction xs as [|c ys IH];cbn [List.length];intro J;[lia|].
 unfold lookup. cbn [rev chosen].
 destruct (Nat.eq_dec j (List.length ys)) as [->|N].
 - rewrite <- (rev_length ys) at 1. rewrite nth_middle. intro A. rewrite A. left. reflexivity.
 - rewrite app_nth1 by (rewrite rev_length;lia). intro A. specialize (IH ltac:(lia) A).
   destruct (active st c);[right|];exact IH.
Qed.
Lemma present d st r : observed d st -> (r<72)%nat ->
 (exists j,(j<8)%nat /\ live st r j=true) -> exists l,selects st r l.
Proof.
 intros H R (j&J&A).
 pose proof (NpcDeepJalIbAgeMatch.matched d st r j H R J) as X. rewrite A in X.
 assert (Y:active st (lookup (route r) j)=true).
 { exact (ReadRoute.bit_value d st (id (cell_at r j)) true (proj2 X)). }
 pose proof (hit_in _ _ _ ltac:(rewrite (proj1 (NpcDeepJalIbTable.found _ R));exact J) Y) as V.
 pose proof (NpcDeepJalIbUnique.onehot _ _ _ H R) as U.
 unfold selects,unique in *. destruct (chosen st (route r)) as [|l xs];[contradiction|].
 exists l. destruct xs;[reflexivity|cbn [List.length] in U;lia].
Qed.
Lemma saved s j q h : NpcDeepJalIbQueue.last s j q=Some h -> writes (cycle s h) q=true.
Proof.
 rewrite (PipelineOrigin.exact_source (fun _=>true) (fun k=>writes (cycle s k) q)
  (@Some nat) (fun k=>NpcDeepJalIbQueue.last s k q) eq_refl (fun _=>eq_refl)).
 intros (b&(_&_&W&_)&E). injection E as <-. exact W.
Qed.
Theorem selected init env s a m h q: DutTrace.legal init env s a -> (m<8)%nat ->
 NpcDeepJalIbQueue.origin s a m=Some (h,q) -> StqFastTypeQBPack.lane (cycle s a) m=true ->
 exists l,selects (cycle s h) q l.
Proof.
 intros L M O V. destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 destruct (NpcDeepJalIbQueue.issue d (cycle s a) _ H R M) as [B _].
 unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O.
 pose proof (NpcDeepJalIbAgeDepth.room d (cycle s a) H _ M V) as U.
 unfold NpcDeepJalIbAgeDepth.real in U.
 destruct (NpcDeepJalIbQueue.bypass _) eqn:F.
 - injection O as <- <-. apply (present d (cycle s a) (64+m)%nat H ltac:(lia)).
   unfold push in U. destruct (flag _ 108053) eqn:Y;[|lia].
   destruct (RobEnqueue.onto (on (cycle s a)) 8 (Z.of_nat m) ltac:(unfold count in U;lia)) as (i&I&T&E).
   exists i. split;[exact I|]. unfold live,destination,target,count.
   rewrite (firing d (cycle s a) _ H I),Y,T,E.
   rewrite (proj2 (Nat.ltb_ge (64+m)%nat 64%nat) ltac:(lia)). replace (64+m-64)%nat with m by lia. apply Z.eqb_refl.
 - destruct (NpcDeepJalIbQueue.last _ _ _) eqn:K;[|discriminate].
   injection O as <- <-. pose proof (saved _ _ _ _ K) as W.
   destruct (NpcDeepJalIbQueue.history _ _ _ _ _ _ L B K) as [A _].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ n L ltac:(lia))) as [e G].
   apply (present e _ (NpcDeepJalIbQueue.position (cycle s a) m) G ltac:(lia)). apply (proj1 (NpcDeepJalIbAgeReduce.valid _ _ (NpcDeepJalIbQueue.position (cycle s a) m) G ltac:(lia))).
   unfold valid_pin. rewrite (proj2 (Nat.ltb_lt _ _) B). exact W.
Qed.
End PipelineValid.
