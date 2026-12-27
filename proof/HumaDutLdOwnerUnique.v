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
From Huma Require Import HumaDutLdOwnerRank.
Import LdOwnerRank LdOwnerOrigin.
From Huma Require Import HumaDutLdOwnerShift HumaDutRobDoneSend HumaDutRobDoneKind
 HumaDutRobDoneAllocation.
Import LdOwnerShift.
Module LdOwnerUnique.
Lemma filtered xs (f:decoder*src->bool) :
 NoDup (map ordinal xs) -> NoDup (map ordinal (filter f xs)).
Proof.
 induction xs as [|x xs IH];[constructor|]. intro N. inversion N as [|? ? K M];subst.
 cbn [filter]. destruct (f x);[|exact (IH M)]. constructor;[|apply IH;exact M].
 intro Q. apply K. apply in_map_iff in Q as [p [E T]].
 apply in_map_iff. exists p. split;[exact E|exact (proj1 (proj1 (filter_In _ _ _) T))].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma at_rank i p : 0<=i<8 -> In p (selected st i lanes) ->
 req st (ordinal p) = true /\ rank st (ordinal p) = i.
Proof.
 intros I P. unfold selected in P. apply filter_In in P as [T V].
 destruct (proj1 (Forall_forall _ _) axes p T) as [B [_ [_ [A S]]]].
 destruct (proj1 (Forall_forall _ _) legal_inputs p T) as [o [_ K]].
 assert (Q:Z.to_nat (Z.of_nat (ordinal p)) = ordinal p) by lia.
 pose proof (issued d st H (fst p) (Z.of_nat (ordinal p)) i o I K
   ltac:(rewrite Q;exact A) ltac:(lia) ltac:(rewrite Q;exact S) V) as [M N].
 now rewrite Q in M,N;split;[exact M|symmetry].
Qed.
Lemma unique i : 0<=i<8 -> selected st i lanes <> [] ->
 exists p,selected st i lanes = [p].
Proof.
 intros I E.
 assert (N:NoDup (map ordinal (selected st i lanes))) by (apply filtered;exact distinct).
 destruct (selected st i lanes) as [|p [|q tl]] eqn:F;[contradiction|now exists p|].
 destruct (at_rank i p I ltac:(rewrite F;now left)) as [A X].
 destruct (at_rank i q I ltac:(rewrite F;right;now left)) as [B Y].
 inversion N as [|? ? R _];subst. exfalso. apply R. left.
 destruct (Nat.lt_trichotomy (ordinal p) (ordinal q)) as [L|[L|L]];[|congruence|].
 - pose proof (RobEnqueue.ordered _ _ _ L A). unfold rank in *. lia.
 - pose proof (RobEnqueue.ordered _ _ _ L B). unfold rank in *. lia.
Qed.
Lemma selected_id i p : 0<=i<8 -> In p (selected st i lanes) ->
 RobEnqueue.active st (ordinal p) /\
 (kind_at st (ordinal p) = 5 \/ kind_at st (ordinal p) = 18) /\
 pair (code st (snd p)) = assigned st (ordinal p).
Proof.
 intros I P. unfold selected in P. apply filter_In in P as [T V].
 destruct (proj1 (Forall_forall _ _) axes p T) as [B [J [X _]]].
 destruct (proj1 (Forall_forall _ _) legal_inputs p T) as [o [O K]].
 destruct J as [Y [A [R [S U]]]].
 split.
 - apply (proj2 (RobSend.accept _ _ H _ B)). rewrite <- X. exact (proj1 (proj1 (andb_true_iff _ _) V)).
 - unfold kind_at,assigned,RobDispatch.index,pick. rewrite A,U,<- Y,<- R,<- S,fields.
   split;[exact (classify d st H _ _ _ I O K V)|reflexivity].
Qed.
Lemma joint b l u : (b<8)%nat -> (l<16)%nat -> RobEnqueue.active st u ->
 RobDispatch.index st u = Z.of_nat (8*l+b) ->
 fire st (SqNextAlloc.route b l) = true /\ packet_kind st b = kind_at st u.
Proof.
 intros B L A X.
 assert (M:((8*l+b) mod 8 = b)%nat).
 { replace (8*l+b)%nat with (b+l*8)%nat by lia. rewrite Nat.mod_add by lia. now apply Nat.mod_small. }
 assert (D:((8*l+b)/8 = l)%nat).
 { replace (8*l+b)%nat with (b+l*8)%nat by lia. rewrite Nat.div_add by lia.
   rewrite Nat.div_small by lia. lia. }
 pose proof (proj2 (RobAllocation.exact_lane d st H (8*l+b) ltac:(lia)) (ex_intro _ u (conj A X))) as F.
 unfold RobAllocation.fire in F. rewrite M,D in F. split;[exact F|].
 apply (RobKind.packet d st H b u B A). rewrite X. rewrite <- M at 2. now rewrite Nat2Z.inj_mod.
Qed.
End Circuit.
Theorem coallocated start0 env snapshots j q k b l :
 DutTrace.legal start0 env snapshots j -> 0<=q<64 -> (b<8)%nat -> (l<16)%nat ->
 latest snapshots j q = Some k -> LdOwnerRead.index (fst (snapshots j)) q = Z.of_nat (8*l+b) ->
 let st := fst (snapshots k) in
 fire st (SqNextAlloc.route b l) = true /\ (packet_kind st b = 5 \/ packet_kind st b = 18).
Proof.
 intros L Q B D W T st. destruct (LdOwnerOrigin.recent _ _ _ _ _ _ L Q W) as [i [I [N [_ Y]]]].
 destruct (proj1 (most_recent _ _ _ _) W) as [K _].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [d H].
 destruct (unique d st H i I N) as [p S].
 destruct (selected_id d st H i p I ltac:(rewrite S;now left)) as [A [C J]].
 unfold vector in Y. fold st in Y. rewrite S in Y. cbn [map fold_right] in Y. rewrite Z.lor_0_r,J in Y.
 assert (G:RobDispatch.index st (ordinal p) = Z.of_nat (8*l+b)).
 { exact (eq_trans (f_equal fst (eq_sym Y)) T). }
 destruct (joint d st H _ _ _ B D A G) as [F X]. split;[exact F|now rewrite X].
Qed.
End LdOwnerUnique.
