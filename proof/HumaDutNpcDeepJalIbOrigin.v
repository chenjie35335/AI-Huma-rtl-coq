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
Module NpcDeepJalIbOrigin.
Lemma decoded_before env s j a : decode_time env s j=Some a -> (a<j)%nat.
Proof.
 induction j as [|j IH];[discriminate|]. cbn [decode_time]. destruct (powered _);[|discriminate].
 destruct (take_decode _);intro E;[inversion E|specialize (IH E)];lia.
Qed.
Lemma renamed_before env s j a : rename_time env s j=Some a -> (S a<j)%nat.
Proof.
 induction j as [|j IH];[discriminate|]. cbn [rename_time]. destruct (powered _);[|discriminate].
 destruct (take_rename _);intro E;[pose proof (decoded_before _ _ _ _ E)|specialize (IH E)];lia.
Qed.
Definition intact s h k:=
 forall v,(h<v<k)%nat -> MatchFtqEdge.writes (cycle s v) (word (cycle s h) 255825)=false.
Definition support env s k t m:=
 forall a,rename_time env s (S t)=Some a -> exists h i,
 NpcDeepJalIbQueue.origin s a m=Some (h,i) /\ (0<h)%nat /\ unique (cycle s h) i /\ intact s h k.
Definition evidence env s k z:=
 let q:=MatchExtract.cut z 118 6 in let l:=MatchExtract.cut z 115 3 in
 FrontPacket.initialized env s k q /\
 forall h u r p,FrontPacket.path env s k q h u r p ->
 NpcDeepJalIqHeld.valid (cycle s h) l /\
 word (cycle s h) (NpcDeepJalIqInstr.stage l)=GprOriginMatch.insn z.
Lemma written env s k z h l: (0<h<k)%nat -> intact s h k ->
 MatchFtqEdge.writes (cycle s h) (word (cycle s h) 255825)=true ->
 NpcDeepJalIqHeld.valid (cycle s h) l -> MatchLatch.packet z=triple (cycle s h) l ->
 evidence env s k z.
Proof.
 intros B U W V X. unfold MatchLatch.packet,triple in X. injection X as A Q D.
 unfold evidence,MatchExtract.cut. cbv zeta. rewrite Q,D.
 split;[right;left;exists h;auto|].
 intros a u r p (_&_&_&[T [Y N]]&_).
 assert (a=h).
 { destruct (Nat.lt_trichotomy a h) as [E|[E|E]];auto.
   - specialize (N h ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence.
   - specialize (U a ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence. }
 subst a. exact (conj V (eq_sym A)).
Qed.
Theorem allocation init env s k t m: DutTrace.legal init env s k ->
 (t<k)%nat -> (m<8)%nat -> GprOriginMatch.insn (packet s t m) mod 128=111 ->
 support env s k t m -> evidence env s k (packet s t m).
Proof.
 intros L T M J S0. pose proof (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) as P.
 pose proof (MatchPipeEdge.replay _ _ _ _ _ P M) as D.
 change (MatchLatch.packet (packet s t m)=packet_at s m (rename_time env s (S t))) in D.
 assert (Z:MatchLatch.packet (packet s t m)<>cleared).
 { intro E. change (fst (fst (MatchLatch.packet (packet s t m))) mod 128=111) in J.
   rewrite E in J. discriminate. }
 destruct (rename_time _ _ _) as [a|] eqn:A;[|contradiction].
 pose proof (renamed_before _ _ _ _ A) as R.
 destruct (S0 _ A) as (h&i&O&H&U&N).
 destruct (recovered _ _ _ a _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O)
   as (B&I&F).
 change (MatchLatch.packet (packet s t m)=queued (cycle s a) m) in D.
 rewrite F in D. unfold send in D.
 assert (Y:word (cycle s h) (port i)<>0).
 { intro X. rewrite X in D. exact (Z D). }
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d G].
 destruct (nonzero _ _ _ G I U Y) as [l Sel].
 destruct (selected _ _ _ _ G I Sel) as (_&V&W&C).
 exact (written env s k (packet s t m) h l ltac:(lia) N W V (eq_trans D C)).
Qed.
End NpcDeepJalIbOrigin.
