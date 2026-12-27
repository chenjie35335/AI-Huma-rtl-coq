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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
From Huma Require Import HumaDutLdOwnerMatrix.
Import LdOwnerMatrix.
From Huma Require Import HumaDutLdOwnerClass.
Import LdOwnerClass.
From Huma Require Import HumaDutLdOwnerMatrixRead HumaDutMatchDispatch HumaDutRobDoneDispatch.
Import LdOwnerMatrixRead.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutLdOwnerOrigin.
Module LdOwnerRank.
Definition sums := [
 [(P 223295 0 485);(P 223296 16 651);(P 223297 67 410);(P 223298 102 719);(P 223299 107 124);(P 223300 113 79);(P 223301 117 535);(P 223302 120 238)];
 [(P 220204 107 196);(P 220205 113 126);(P 220206 117 582);(P 220207 120 303);(P 220209 123 610);(P 220210 129 64);(P 220211 130 498);(P 220212 132 762)];
 [(P 220223 107 197);(P 220224 113 127);(P 220225 117 583);(P 220226 120 304);(P 220227 123 611);(P 220228 129 65);(P 220229 130 499);(P 220230 132 763)];
 [(P 220241 107 198);(P 220242 113 128);(P 220244 117 584);(P 220245 120 305);(P 220246 123 612);(P 220247 129 66);(P 220248 130 500);(P 220249 132 764)];
 [(P 220260 107 199);(P 220261 113 129);(P 220262 117 585);(P 220263 120 306);(P 220264 123 613);(P 220265 129 67);(P 220267 130 501);(P 220268 132 765)];
 [(P 220279 107 200);(P 220280 113 130);(P 220281 117 586);(P 220282 120 307);(P 220283 123 614);(P 220284 129 68);(P 220285 130 502);(P 220286 132 766)];
 [(P 220298 107 201);(P 220299 113 131);(P 220300 117 587);(P 220301 120 308);(P 220303 123 615);(P 220304 129 69);(P 220305 130 503);(P 220306 132 767)];
 [(P 220317 107 202);(P 220318 113 132);(P 220319 117 588);(P 220320 120 309);(P 220321 123 616);(P 220322 129 70);(P 220323 130 504);(P 220324 132 768)]].
Definition acts := [(P 220184 102 782);(P 220186 103 20);(P 220188 103 53);(P 220190 103 83);(P 220193 103 110);(P 220195 103 134);(P 220197 103 155);(P 220199 103 171)].
Definition zero := P 0 0 0.
Definition source j := nth j acts zero.
Definition acc i j := nth j (nth i sums []) zero.
Definition add i j :=
 let p := source j in let r := acc i j in
 let a := match j with O => RV.lit 4 0 | S h => ref (acc i h) end in
 let x := if (j <? i)%nat then RobTally.send1 (id p) else RV.lit 4 0 in
 at_pin p 1 /\ drives r 4 (VExprBinOp VBinAdd a x).
Definition steps i n := fold_right (fun j P => add i j /\ P) True (seq 0 n).
Lemma checked : fold_right (fun i P => steps i 8 /\ P) True (seq 0 8).
Proof. vm_compute. repeat constructor. Qed.
Definition req st j := flag_of st (source j).
Definition rank st i := RobTally.tally (req st) i.
Definition prefix st i j := rank st (Nat.min i j).
Definition term st i j := if (j <? i)%nat then req st j else false.
Lemma following st i j : prefix st i (S j) = prefix st i j + Z.b2z (term st i j).
Proof.
 unfold prefix,rank,term. destruct (j <? i)%nat eqn:L.
 - apply Nat.ltb_lt in L. rewrite !Nat.min_r by lia. reflexivity.
 - apply Nat.ltb_ge in L. rewrite !Nat.min_l by lia. now rewrite Z.add_0_r.
Qed.
Lemma valid i j : (i<8)%nat -> (j<8)%nat -> add i j.
Proof.
 intros I J. exact (lookup_list (add i) _ j
   (lookup_list (fun i => steps i 8) _ i checked ltac:(apply in_seq;lia)) ltac:(apply in_seq;lia)).
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma component i j : at_pin (source j) 1 ->
 G 4 (if (j <? i)%nat then RobTally.send1 (id (source j)) else RV.lit 4 0)
 (Z.b2z (term st i j)).
Proof.
 intro T. unfold term. destruct (j <? i)%nat;[|split;[cbn;lia|reflexivity]].
 pose proof (StqWrite.flagbit _ _ H _ T) as X. unfold req.
 split;[destruct (flag_of _ _);cbn;lia|].
 unfold ev,RobTally.send1,join,node,RV.cast. cbn [evalExpr].
 unfold PhysicalGuard.read in X. rewrite X. destruct (flag_of st _);reflexivity.
Qed.
Lemma pair a b x y : G 4 a x -> G 4 b y -> ev d st (VExprBinOp VBinAdd a b) = value 4 (x+y).
Proof.
 intros [X A] [Y B]. unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
 change (Sret (HMapBits (szBAdd (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (x+y)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof].
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
Lemma count i j : (i<8)%nat -> (j<8)%nat ->
 G 4 (ref (acc i j)) (prefix st i (S j)).
Proof.
 intros I. induction j as [j IH] using lt_wf_ind. intro J.
 destruct (valid i j I J) as [T R].
 assert (A:G 4 (match j with O=>RV.lit 4 0|S k=>ref (acc i k) end) (prefix st i j)).
 { destruct j;[unfold prefix,rank;rewrite Nat.min_0_r;split;[cbn;lia|reflexivity]|apply IH;lia]. }
 assert (C:0<=prefix st i (S j)<2^4).
 { unfold prefix,rank. pose proof (RobTally.range (req st) (Nat.min i (S j))). lia. }
 split;[exact C|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply resize_same;[lia|exact C|]. rewrite following. exact (pair _ _ _ _ A (component i j T)).
Qed.
Lemma total i : (i<8)%nat -> G 4 (ref (acc i 7)) (rank st i).
Proof.
 intro I. pose proof (count i 7 I ltac:(lia)) as C. unfold prefix in C.
 now rewrite Nat.min_l in C by lia.
Qed.
End Run.
End LdOwnerRank.
