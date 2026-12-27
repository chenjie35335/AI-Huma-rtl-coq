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
From Huma Require Import HumaDutNpcDeepJalIbTable.
Import NpcDeepJalIbTable.
Module NpcDeepJalIbSelected.
Lemma empty st r:chosen st r=[] -> value_of st r=0.
Proof.
 induction r as [|c xs IH];cbn [chosen value_of];[reflexivity|].
 destruct (active st c);[discriminate|]. intro A. rewrite (IH A);reflexivity.
Qed.
Lemma single st r l:chosen st r=[l] -> value_of st r=entry st l.
Proof.
 induction r as [|c xs IH];cbn [chosen value_of];[discriminate|].
 destruct (active st c).
 - intro E. inversion E. rewrite (empty _ _ H1),Z.lor_0_l;reflexivity.
 - rewrite Z.lor_0_r. exact IH.
Qed.
Lemma source d st r l: observed d st -> (List.length r<=8)%nat ->
 check (WbRobMask.cache pages) r=true ->
 In l (chosen st r) -> 0<=l<8 /\ fire st l=true.
Proof.
 intros H. induction r as [|c xs IH];[intros _ _ X;inversion X|].
 cbn [chosen check List.length]. intros I V. apply andb_true_iff in V as [A B].
 assert (W:In l (chosen st xs) -> 0<=l<8 /\ fire st l=true).
 { destruct xs as [|a t];[simpl;tauto|].
   apply andb_true_iff in B as [_ E]. exact (IH ltac:(lia) E). }
 destruct (active st c) eqn:C;[|exact W]. intros [X|X];[subst l|auto].
 split;[lia|]. unfold active in C.
 rewrite (ReadRoute.bit_value _ _ _ _ (control d st H pages (List.length xs) c ltac:(lia) A)) in C.
 apply andb_true_iff in C. exact (proj1 C).
Qed.
Definition port i:=id (top (route i)).
Definition selects st i l:=chosen st (route i)=[l].
Definition unique st i:=(List.length (chosen st (route i))<=1)%nat.
Theorem selected d st i l:observed d st -> (i<72)%nat -> selects st i l ->
 0<=l<8 /\ NpcDeepJalIqHeld.valid st l /\ MatchFtqEdge.writes st (word st 255825)=true /\
 MatchPipe.projection (word st (port i)) 11 4=triple st l.
Proof.
 intros H I S. destruct (found _ I) as [N A]. unfold selects in S.
 assert (U:(List.length (route i)<=8)%nat) by lia.
 destruct (source _ _ _ l H U A ltac:(rewrite S;now left)) as [B F].
 destruct (allocated _ _ H _ B F) as [V W].
 split;[exact B|]. split;[exact V|]. split;[exact W|].
 unfold port. rewrite (MatchFtqBus.same _ _ _ _ _ (NpcDeepJalIbMux.data _ _ H pages _ U A)),(single _ _ _ S).
 exact (NpcDeepJalIbEntry.packet _ _ _ H B).
Qed.
Theorem nonzero d st i:observed d st -> (i<72)%nat -> unique st i -> word st (port i)<>0 ->
 exists l,selects st i l.
Proof.
 intros H I U P. destruct (found _ I) as [N A]. unfold selects,unique in *.
 destruct (chosen st (route i)) as [|x [|y t]] eqn:C;cbn [List.length] in U;[|exists x;reflexivity|lia].
 exfalso. apply P. unfold port. rewrite (MatchFtqBus.same _ _ _ _ _ (NpcDeepJalIbMux.data _ _ H pages (route i) ltac:(lia) A)).
 exact (empty _ _ C).
Qed.
End NpcDeepJalIbSelected.
