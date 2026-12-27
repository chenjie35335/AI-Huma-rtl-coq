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
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
From Huma Require Import HumaDutNpcDeepLdPosition HumaDutRobDoneEnqueue HumaDutNpcDeepLdBrLive.
Module NpcDeepLdDistinct.
Import LdOwnerHistory NpcDeepLdWindow WbRobRetained.
Lemma origin_of init env s t q k n: DutTrace.legal init env s t -> 0<=q<64 ->
 latest s t q=Some k -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 exists p,In p lanes /\ WbRobEnqueue.targets (fst(s k)) n (ordinal p) /\
 cut (code (fst(s k)) (snd p)) 14 6=q.
Proof.
 intros L B W T. destruct (LdOwnerWinner.recent _ _ _ _ _ _ L B W) as [r [E [G Y]]].
 destruct (proj1 (most_recent _ _ _ _) W) as [K _].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 set (st:=fst(s k)) in *.
 destruct (LdOwnerOrigin.slot r G) as [i [xs [I [C [Z0 [M V]]]]]].
 cbn [fst snd] in I,C,Z0,M,V. destruct xs as [|x xs];[discriminate|].
 destruct (LdOwnerMatrixRead.evaluate d st H i x xs lanes I C legal_inputs) as [[_ D] Q].
 assert (N:selected st i lanes<>[]).
 { intro Z. pose proof (LdOwnerWinner.no_fire d st H (map adapter (x::xs)) (en r)
    ltac:(rewrite length_map;exact Z0) (Q Z) V) as A.
   rewrite (LdOwnerEnable.enabled _ _ _ _ H B E) in A. discriminate. }
 destruct (LdOwnerUnique.unique d st H i I N) as [p S0].
 assert (In p (selected st i lanes)) as P by (rewrite S0;now left).
 destruct (LdOwnerUnique.selected_id d st H i p I P) as [A [_ J]].
 exists p. split;[apply filter_In in P;tauto|].
 pose proof (proj1 (Forall_forall _ _) sources _ G) as [_ [R _]].
 rewrite <-M in D. change (rd d st (id (meta r)) = value 20 (vector st i lanes)) in D.
 rewrite (proj1 (Frame.typed _ _ H _ _ _ _ R)) in D.
 unfold vector in D. rewrite S0 in D. cbn [map fold_right] in D. rewrite Z.lor_0_r in D.
 assert (U:word st (id (meta r))=code st (snd p)) by (unfold word at 1;now rewrite D).
 split.
 - split;[exact A|]. unfold tag_pair,grab in Y. rewrite U in Y.
   change (identity (fst(s t)) q=LdOwnerOrigin.pair (code st (snd p))) in Y.
   rewrite J in Y. exact (eq_trans (f_equal fst (eq_sym Y)) T).
 - rewrite <-U. exact (NpcDeepLdPosition.slot _ _ H _ _ B E).
Qed.
Lemma inj ps p r:NoDup (map ordinal ps) -> In p ps -> In r ps -> ordinal p=ordinal r -> p=r.
Proof.
 induction ps as [|x xs IH];[contradiction|]. intros D [->|P] [E|R] T.
 - exact E.
 - inversion D;subst. exfalso. apply H1. rewrite T. now apply in_map.
 - subst x. inversion D;subst. exfalso. apply H1. rewrite <-T. now apply in_map.
 - inversion D;subst. now apply IH.
Qed.
Lemma exclusive init env s t q r n:
 DutTrace.legal init env s (S t) -> (0<t)%nat ->
 0<=q<64 -> active s t q -> present s q t=true -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 0<=r<64 -> active s t r -> present s r t=true -> LdOwnerRead.index (fst(s t)) r=Z.of_nat n ->
 q=r.
Proof.
 intros L T Q O B X R P C Y. pose proof (DutEdge.previous _ _ _ _ L) as A.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q O B X) as (k&W&_&U).
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ r t n L ltac:(lia) R P C Y) as (a&V&_&J).
 pose proof (proj1 W) as K. pose proof (proj1 V) as M.
 destruct (Nat.lt_trichotomy k a) as [F|[F|F]].
 - pose proof (proj2 (allocation _ _ _ _ _ _ _ A R V Y)) as Z0. rewrite (U a ltac:(lia)) in Z0. discriminate.
 - subst a. destruct (origin_of _ _ _ _ _ _ _ A Q (recent _ _ _ _ W) X) as (p&I&E&G).
   destruct (origin_of _ _ _ _ _ _ _ A R (recent _ _ _ _ V) Y) as (b&H&D&S0).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k A ltac:(lia))) as [d Z0].
   pose proof (inj _ _ _ distinct I H (WbRobEnqueue.same _ _ _ _ _ Z0 E D)). congruence.
 - pose proof (proj2 (allocation _ _ _ _ _ _ _ A Q W X)) as Z0. rewrite (J k ltac:(lia)) in Z0. discriminate.
Qed.
End NpcDeepLdDistinct.
