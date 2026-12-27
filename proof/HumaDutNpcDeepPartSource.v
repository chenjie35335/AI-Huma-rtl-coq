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
 HumaDutStq HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
Module NpcDeepPartSource.
Import ReadZero ExLoadMux WbRobLanes SqNextSensors.
Definition gates:= [(L 53470 510 1184,L 53469 508 525,L 57535 510 1181);
 (L 53477 510 1180,L 53476 508 485,L 57546 510 1178);
 (L 53485 510 1177,L 53483 508 481,L 57557 510 1175);
 (L 53492 510 1174,L 53491 508 477,L 57568 510 1172)].
Definition attached l x :=
 let ' (c,r):=fst x in let ' (a,b,u):=snd x in
 id (pulse l)=Stq.id (issued r) /\ id (ld c)=Stq.id (grant r) /\ id (address l)=id (out (rob c)) /\ atwidth (valid c) 1 /\ atwidth b 1 /\ atwidth u 1 /\
 drives a 1 (la (op (valid c)) (op b)) /\
 drives (pulse l) 1 (VExprBinOp VBinBAnd (op a) (op u)) /\
 (forall st, pick st 7 (primary (rob c))=SqNextSignals.rob_tag st r).
Definition connections:=List.combine (rev (List.combine ExLoadPaths.channels SqNextSensors.ports)) gates.
Lemma table: Forall2 attached WbRobLanes.lanes connections.
Proof.
 do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor.
Qed.
Definition read_ld st n := exists r q, In r SqNextSensors.ports /\ LdOwnerLive.routes st r q /\
 StqWrite.flag_of st (issued r)=true /\ StqWrite.flag_of st (grant r)=true /\
 0<=q<64 /\ LdOwnerRead.index st q=Z.of_nat n.
Definition read_sc st n := exists c, In c ExLoadPaths.channels /\ flag st (id (ld c))=false /\
 flag st (id (sc c))=true /\ pick st 7 (secondary (rob c))=Z.of_nat n.
Theorem source init env s j n : DutTrace.legal init env s j ->
 let st:=fst(s j) in WbRobLoadFire.claims st n -> read_ld st n \/ read_sc st n.
Proof.
 intros D st (l&X&V&T).
 assert (Y:exists x,In x connections /\ attached l x).
 { revert X. pose proof table as A. induction A as [|a b u v P A IH];[contradiction|].
   intros [E|E];[subst a;exists b;split;[now left|exact P]|destruct (IH E) as (z&M&B);exists z;split;[now right|exact B]]. }
 destruct Y as [[[c r] [[a b] u]] [M F]].
 pose proof (in_combine_l _ _ _ _ M) as G. apply (proj2 (in_rev _ _)) in G.
 pose proof (in_combine_l _ _ _ _ G) as I. pose proof (in_combine_r _ _ _ _ G) as J.
 destruct (Frame.at_edge _ _ _ _ D) as [d H].
 destruct F as (W1&W2&Q&A&B&C&E&O&U).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ B)) as K.
 pose proof (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H _ _ _ _ _ _ _ O K (tap_bit _ _ H _ _ _ C))) as Z.
 change (flag st (id (pulse l)) = (flag st (id (valid c)) && flag st (id b) && flag st (id u))) in Z.
 pose proof V as Fire. rewrite Z,!andb_true_iff in V. destruct V as [[V _] _].
 pose proof (proj1 (Forall_forall _ _) (ExLoadPaths.on_trace _ _ _ _ D) _ I) as R.
 change (result st c) in R. destruct R as (A0&_&_&_&_&ID).
 rewrite Q,ID in T. rewrite A0 in V. unfold active in V. unfold select in T.
 destruct (flag st (id (ld c))) eqn:X0.
 - left. destruct (LdOwnerLive.read_port _ _ _ _ _ D J) as (q&B0&N&H0&_).
   exists r,q. split;[exact J|]. split;[exact B0|]. split;[unfold StqWrite.flag_of;rewrite <-W1;exact Fire|]. split;[unfold StqWrite.flag_of;rewrite <-W2;exact X0|]. split;[exact N|].
   fold st in H0. rewrite <-H0. exact (eq_trans (eq_sym (U st)) T).
 - cbn [orb] in V. rewrite V in T. right. exists c. auto.
Qed.
End NpcDeepPartSource.
