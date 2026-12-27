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
Module NpcDeepJalIbUnique.
Lemma different st r i j:(i<j<8)%nat -> on st i=true ->
 destination st r i<>destination st r j.
Proof.
 intros N Y. pose proof (strict st i j (proj1 N) Y) as D.
 unfold destination,index,count in *. pose proof (RobTally.range (on st) i).
 pose proof (RobTally.range (on st) j). destruct (Nat.ltb r 64);[|lia]. intro E.
 pose proof (Z.div_mod (word st 249999 + RobTally.tally (on st) i) 64 ltac:(lia)) as M.
 pose proof (Z.div_mod (word st 249999 + RobTally.tally (on st) j) 64 ltac:(lia)) as P.
 rewrite E in M. lia.
Qed.
Lemma trace d st r xs:observed d st -> (r<72)%nat -> (List.length xs<=8)%nat ->
 NpcDeepJalIbMux.check (WbRobMask.cache NpcDeepJalIbTable.pages) xs=true ->
 NpcDeepJalIbCompare.checked r xs ->
 chosen st xs=[] \/ exists j,chosen st xs=[Z.of_nat j] /\ (j<List.length xs)%nat /\
 on st j=true /\ destination st r j=target r.
Proof.
 intros H R. induction xs as [|c ys IH];[left;reflexivity|].
 cbn [List.length chosen NpcDeepJalIbMux.check NpcDeepJalIbCompare.checked].
 intros N T [A B]. apply andb_true_iff in T as [X T].
 assert (Q:chosen st ys=[] \/ exists j,chosen st ys=[Z.of_nat j] /\ (j<List.length ys)%nat /\
 on st j=true /\ destination st r j=target r).
 { destruct ys;[left;reflexivity|]. apply andb_true_iff in T as [_ T]. exact (IH ltac:(lia) T B). }
 destruct (active st c) eqn:C.
 - pose proof (ReadRoute.bit_value _ _ _ _ (control d st H NpcDeepJalIbTable.pages (List.length ys) c ltac:(lia) X)) as G.
   unfold active in C. rewrite G,andb_true_iff in C. destruct C as [F M].
   assert (J:(List.length ys<8)%nat) by lia.
   pose proof (matched d st r _ _ H R J A M) as D.
   pose proof (proj1 (allocated d st H (Z.of_nat (List.length ys)) ltac:(lia) F)) as U.
   destruct Q as [Q|(j&Q&K&V&P)].
   + right. exists (List.length ys). rewrite Q. split;[reflexivity|split;[lia|exact (conj U D)]].
   + exfalso. exact (different st r j (List.length ys) (conj K J) V (eq_trans P (eq_sym D))).
 - destruct Q as [Q|(j&Q&K&V&P)];[now left|right;exists j;auto with arith].
Qed.
Theorem onehot d st i:observed d st -> (i<72)%nat -> unique st i.
Proof.
 intros H I. destruct (NpcDeepJalIbTable.found _ I) as [Q V].
 unfold unique. destruct (trace d st i (route i) H I ltac:(lia) V (checked_all _ I)) as [X|(j&X&_)];
 rewrite X;cbn;lia.
Qed.
Definition path env s k t m:=
 forall a,rename_time env s (S t)=Some a -> exists h i,
 NpcDeepJalIbQueue.origin s a m=Some (h,i) /\ (0<h)%nat /\ intact s h k.
Theorem allocation init env s k t m:DutTrace.legal init env s k -> (t<k)%nat -> (m<8)%nat ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> path env s k t m -> evidence env s k (packet s t m).
Proof.
 intros L T M J P. apply (NpcDeepJalIbOrigin.allocation _ _ _ _ _ _ L T M J).
 intros a A. destruct (P _ A) as (h&i&O&H&N). exists h,i. split;[exact O|]. split;[exact H|].
 split;[|exact N]. pose proof (renamed_before _ _ _ _ A) as R.
 destruct (recovered _ _ _ a _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O) as (B&I&_).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d G].
 exact (onehot _ _ _ G I).
Qed.
End NpcDeepJalIbUnique.
