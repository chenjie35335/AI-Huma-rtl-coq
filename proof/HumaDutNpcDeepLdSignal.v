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
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutExLoadAgCheck.
Import Stq StqUpdate StqWrite ExLoadAgCheck ExLoadAgPath ExLoadAgSelect.
From Huma Require Import HumaDutNpcDeepLdLine.
Import NpcDeepLdLine ExLoadAgUpdate.
Module NpcDeepLdSignal.
Section Entry.
Variables d st:State.
Hypothesis H:observed d st.
Lemma part q x l y:0<=q<64 -> good_src x ->
 certified (row_at cells) (LdOwnerPins.route q) x l y ->
 win st l=true -> flag_of st (active l)=true.
Proof.

 intros B [V [W [R [E F]]]] [A [K [C [D [P [Q M]]]]]] X.
 destruct (LdOwnerPins.valid _ B) as (_ & _ & _ & [J [T _]] & [U [G _]] & _).
 pose proof (StqWrite.flagbit _ _ H _ K) as S.  
   pose proof (ExLoadAgSelect.equal _ _ H _ _ _ _ _ _ C (StqWrite.full _ _ H _ 7 ltac:(lia) R) (StqWrite.full _ _ H _ 7 ltac:(lia) T)) as Z.
   pose proof (ExLoadAgSelect.equal _ _ H _ _ _ _ _ _ D (StqWrite.full _ _ H _ 1 ltac:(lia) E) (StqWrite.full _ _ H _ 1 ltac:(lia) G)) as Z'.
   pose proof (conjunction _ _ H _ _ _ _ _ Q (conjunction _ _ H _ _ _ _ _ P (StqWrite.flagbit _ _ H _ A) Z) Z') as L.
   unfold win in X. rewrite X in S.
   unfold PhysicalGuard.read in L,S. rewrite S in L.
   remember (_ && _ && _) as z eqn:K0 in L. destruct z;[|discriminate].
   symmetry in K0.  rewrite !andb_true_iff in K0. tauto.
Qed.
End Entry.
Theorem on_trace start env s t q : DutTrace.legal start env s t -> 0<=q<64 ->
 let st:=fst(s t) in accepted st q=true -> exists r, In r ports /\ fires st r q /\
 packet st (src r)=LdOwnerHistory.identity st q /\ f3 st q=funct st (src r).
Proof.
 intros L B st Ac. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ExLoadAgSelect.on_trace _ _ _ _ _ L B Ac) as P.
 pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 pose proof (proj1 (forallb_forall _ _) NpcDeepLdLine.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 unfold NpcDeepLdLine.test in Y. rewrite Z2Nat.id in Y by lia. cbv zeta in Y.
 apply andb_prop in Y as [Y Y3]. apply andb_prop in Y as [Y Y2]. apply andb_prop in Y as [Y0 Y1].
 set (u:=ExLoadAgPath.route q) in *. destruct W as (J & T & A & C & D & E).
 destruct srcs as (R0 & R1 & R2 & R3).
 pose proof (any d st H u _ T (proj1 (proj2 A)) (proj1 (proj2 C))
     (proj1 (proj2 D)) (proj1 (proj2 E)) Ac) as V.
 fold st in P. unfold selected,choose in P. fold u in P.
 destruct (win st (s0 u)) eqn:S0.
 { exists lane0. split;[unfold ports;cbn [In];tauto|].
   exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y0 (part d st H _ _ _ _ B R0 A S0)) P). }
 destruct (win st (s1 u)) eqn:S1.
 { exists lane1. split;[unfold ports;cbn [In];tauto|].
   exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y1 (part d st H _ _ _ _ B R1 C S1)) P). }
 destruct (win st (s2 u)) eqn:S2.
 { exists lane2. split;[unfold ports;cbn [In];tauto|].
   exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y2 (part d st H _ _ _ _ B R2 D S2)) P). }
 destruct (win st (s3 u)) eqn:S3;[|discriminate].
 { exists lane3. split;[unfold ports;cbn [In];tauto|].
   exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y3 (part d st H _ _ _ _ B R3 E S3)) P). }
Qed.
End NpcDeepLdSignal.
