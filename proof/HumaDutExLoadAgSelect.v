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
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgPins.
Import ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutArbBus HumaDutExLoadAgUpdate HumaDutExLoadAgPath.
Module ExLoadAgSelect.
Import ExLoadAgPath ExLoadAgUpdate.
Local Opaque ExLoadAgPath.route src0 src1 src2 src3.
Definition win st l := flag_of st (hit l).
Definition choose st u :=
 if win st (s0 u) then src0 else if win st (s1 u) then src1
 else if win st (s2 u) then src2 else src3.
Definition selected st q := choose st (route q).
Definition packet st x := (word st (id (rob x)) mod 128,word st (id (epoch_in x)) mod 2).
Definition funct st x := word st (id (fun_in x)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma equal k w e f x y :
  drives k 1 (VExprBinOp VBinEq e f) ->
  good d st w e x -> good d st w f y -> PhysicalGuard.read d st (id k) (x =? y).
Proof.
  intros T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma emit q x l y v : 0<=q<64 -> good_src x ->
 certified (row_at cells) (LdOwnerPins.route q) x l y ->
 good d st 65 y v ->
 good d st 65 (ref (outp l)) (if win st l then ArbBus.val st (fields x) else v) /\
 (win st l = true -> packet st x = LdOwnerHistory.identity st q).
Proof.
 intros B [V [W [R [E F]]]] [A [K [C [D [P [Q M]]]]]] Y.
 destruct (LdOwnerPins.valid _ B) as (_ & _ & _ & [J [T _]] & [U [G _]] & _).
 pose proof (StqWrite.flagbit _ _ H _ K) as S. split.
 - pose proof (ArbBus.evaluate _ _ _ H V) as O. rewrite W in O.
   exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) S O Y).
 - intro X.
   pose proof (equal _ _ _ _ _ _ C (StqWrite.full _ _ H _ 7 ltac:(lia) R) (StqWrite.full _ _ H _ 7 ltac:(lia) T)) as Z.
   pose proof (equal _ _ _ _ _ _ D (StqWrite.full _ _ H _ 1 ltac:(lia) E) (StqWrite.full _ _ H _ 1 ltac:(lia) G)) as Z'.
   pose proof (conjunction _ _ H _ _ _ _ _ Q (conjunction _ _ H _ _ _ _ _ P (StqWrite.flagbit _ _ H _ A) Z) Z') as L.
   unfold win in X. rewrite X in S.
   unfold PhysicalGuard.read in L,S. rewrite S in L.
   remember (_ && _ && _) as z eqn:K0 in L. destruct z;[|discriminate].
   symmetry in K0. rewrite !andb_true_iff,!Z.eqb_eq in K0.
   destruct K0 as [[_ H1] H2]. unfold packet,LdOwnerHistory.identity,LdOwnerRead.index,owner_flag.
   now rewrite H1,H2,J,U.
Qed.
Lemma any u p :
 drives p 1 (VExprUniOp VUniOr (bits4 u)) ->
 member (row_at cells) (hit (s0 u)) 1 -> member (row_at cells) (hit (s1 u)) 1 ->
 member (row_at cells) (hit (s2 u)) 1 -> member (row_at cells) (hit (s3 u)) 1 ->
 flag_of st p = true ->
 win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u) = true.
Proof.
 intros T A B C D. apply (StqWrite.flagbit _ _ H) in A,B,C,D.
 assert (R: PhysicalGuard.read d st (id p)
    (win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u))).
 { apply (compute _ _ H _ _ _ _ _ _ T).
   assert (as_good:forall p b,PhysicalGuard.read d st (id p) b -> good d st 1 (ref p) (Z.b2z b)).
   { intros t b X. split;[destruct b;cbn;lia|exact X]. }
   pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
     (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (as_good _ _ A) (as_good _ _ B))
     (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (as_good _ _ C) (as_good _ _ D))) as [_ V].
   unfold ev,RV.resize,RV.cast,bits4. cbn [evalExpr].
   unfold ev in V. cbv [Z.add Pos.add Pos.add_carry] in V. rewrite V.
   unfold win. destruct (flag_of st (hit (s0 u))), (flag_of st (hit (s1 u))),
    (flag_of st (hit (s2 u))), (flag_of st (hit (s3 u)));reflexivity. }
 pose proof (Stq.result _ _ H _ _ _ _ T R) as U.
 unfold flag_of,flag at 1. rewrite U.
 destruct (_ || _ || _ || _);[reflexivity|discriminate].
Qed.
End Run.
Theorem on_trace start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st := fst (snapshots j) in accepted st q = true ->
 packet st (selected st q) = LdOwnerHistory.identity st q /\
 f3 st q = funct st (selected st q).
Proof.
 intros L B st Ac. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 set (u:=route q) in *. destruct W as (J & T & A & C & D & E).
 destruct srcs as (R0 & R1 & R2 & R3).
 pose proof (any d st H u _ T (proj1 (proj2 A)) (proj1 (proj2 C))
     (proj1 (proj2 D)) (proj1 (proj2 E)) Ac) as V.
 assert (Z: good d st 65 (RV.lit 65 0) 0) by (split;[lia|reflexivity]).
 destruct (emit d st H _ _ _ _ _ B R3 E Z) as [Y3 G3].
 destruct (emit d st H _ _ _ _ _ B R2 D Y3) as [Y2 G2].
 destruct (emit d st H _ _ _ _ _ B R1 C Y2) as [Y1 G1].
 destruct (emit d st H _ _ _ _ _ B R0 A Y1) as [Y0 G0].
 pose proof (Stq.result _ _ H _ _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))) (proj2 Y0)) as O.
 fold st in O. unfold f3,grab. rewrite <- J,O. unfold selected,choose. fold u.
 assert (F:forall x, good_src x -> cut (ArbBus.val st (fields x)) 8 3 = funct st x).
 { intros x [X [U [_ [_ K]]]]. exact (ArbBus.slice _ _ _ 8 3 _ H X ltac:(lia) ltac:(lia) ltac:(lia) K). }
 destruct (win st (s0 u)) eqn:S0;[exact (conj (G0 eq_refl) (F _ R0))|].
 destruct (win st (s1 u)) eqn:S1;[exact (conj (G1 eq_refl) (F _ R1))|].
 destruct (win st (s2 u)) eqn:S2;[exact (conj (G2 eq_refl) (F _ R2))|].
 destruct (win st (s3 u)) eqn:S3;[exact (conj (G3 eq_refl) (F _ R3))|discriminate].
Qed.
End ExLoadAgSelect.
