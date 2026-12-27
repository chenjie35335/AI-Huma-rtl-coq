From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutCsrPathIqRatWriter
 HumaDutCsrPathIqPrepaid HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqSampled HumaDutCsrPathIqDependency
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutNpcDeepTagUnited HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutCsrPathIqVersion HumaDutCsrPathIqAmoTrace
 HumaDutCsrPathOldRelease HumaDutCsrPathIqByVersion HumaDutCsrPathOldMove HumaDutMoveShape HumaDutMoveFlow
 HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqLimitOrigin HumaDutCsrPathExtraRat HumaDutCsrPathFreeClaim
 HumaDutCsrPathRefEdge HumaDutCsrPathIqRatExact HumaDutCsrPathRefBound HumaDutCsrPathRefReach HumaDutCsrPathRefSeed
 HumaDutCsrPathRefConserve HumaDutCsrPathSnapRepair HumaDutCsrPathExtraTag HumaDutCsrPathIqLimitDelta HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathIqLimitProtect.
Module CsrPathIqLimitReach.
Import CsrPathIqRatCount CsrPathIqRatFlow CsrPathIqLimitProtect CsrPathRefEdge CsrPathRefConserve.
Definition separated env s k :=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true -> CsrPathRefSeed.separated env s j.
Lemma skip_last f g v n: f (Z.of_nat (S n))<>v ->
 (forall r,0<r<=Z.of_nat n -> f r=g r) -> tally f v (S n)=tally g v n.
Proof.
 intros U X. cbn [tally]. rewrite (ext f g _ _ X). unfold unit_at.
 rewrite (proj2 (Z.eqb_neq _ _) U),Z.add_0_r. reflexivity.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis S0:separated env s k.
Lemma counted j:(0<j<k)%nat -> ExDivTrace.rst env j=true -> safe env s j -> exact_at s j.
Proof.
 intros J R F i I v V.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as W.
 assert (A:CsrPathIqRatAlign.aligned env s k) by (right;auto).
 apply (CsrPathIqRatCount.series s j i v (CsrPathIqRatAlign.accurate_at _ _ _ _ _ L A J R) I).
 apply (CsrPathIqRatExact.exact_count _ _ _ _ v W ltac:(lia) V).
 intros q U Y. split;[exact (CsrPathIqRatAlign.accurate_at _ _ _ _ q L A ltac:(lia) Y)|].
 intros x X. exact (proj2 (F q U Y) x ltac:(lia)).
Qed.
Theorem reach j:(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 preserved (fst(s j)) /\ (forall i,(i<=8)%nat -> protected s j i) /\ CsrPathRefBound.aligned env s j.
Proof.
 induction j as [j IH] using lt_wf_ind. intros J R. destruct j as [|j];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 assert (D:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b V;apply N;lia).
 assert (Q:StqFastTypeQBUnited.pending env s (S j)) by (intros a V;apply P;lia).
 assert (W:safe env s (S j)) by (intros q B E;exact (proj1 (IH q ltac:(lia) ltac:(lia) E))).
 assert (H:forall q,(0<q<S j)%nat -> ExDivTrace.rst env q=true -> forall i,(i<=8)%nat -> protected s q i)
 by (intros q B E;exact (proj1 (proj2 (IH q ltac:(lia) ltac:(lia) E)))).
 pose proof (counted _ J R W) as C.
 pose proof (CsrPathSnapRepair.retiring _ _ _ _ U D Q (CsrPathRefConserve.sufficient _ _ _ _ U W)) as T.
 pose proof (S0 _ J R) as Sep. pose proof (CsrPathRefBound.fresh _ _ _ _ U Sep T) as F.
 pose proof (all_slots _ _ _ _ U D Q R H F C) as G.
 assert (A:CsrPathRefBound.aligned env s (S j)).
 { intros i I st E B Z t m p Launch El.
   pose proof (owner _ _ _ _ U D Q R H F C i I E ltac:(intros h M;apply G;lia)) as Op.
   set (v:=Prf.preg st i). fold st v in Op.
   assert (V:0<v<128).
   { pose proof (T i I E) as Nz. change (v<>0) in Nz.
     assert (0<=v<128) by exact (bitSlice_bounds 95 102 (word st (Dest.row i))). lia. }
   pose proof (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ U Launch)) as Wr.
   pose proof (CsrPathIqSampled.position _ _ _ _ _ U I E) as Pos.
   pose proof (proj1 (proj1 (proj2 (proj1 Launch)))) as M.
   pose proof (proj1 (proj1 (proj1 Launch))) as Time.
   pose proof (proj1 (proj1 (proj2 Launch))) as WS.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p U ltac:(lia))) as [d Obs].
   refine (Z.le_trans _ _ _ _ (CsrPathIqLimitDelta.bound d _ Obs v m M)).
   apply Z.eq_le_incl.
   refine (eq_trans (C i ltac:(lia) v V) _). apply skip_last.
   - change (read s (S j) i 32<>v).
     rewrite (proj2 (G i ltac:(lia) 32 ltac:(lia)) eq_refl). exact (not_eq_sym Op).
   - intros r B0. exact (CsrPathIqLimitOrigin.aligned _ _ _ _ U D Q R i p m r Pos Wr I ltac:(lia)). }
 split;[split;[exact F|]|exact (conj G A)].
 intros v V. exact (CsrPathRefBound.high _ _ _ _ U Sep T A v V 8 ltac:(lia)).
Qed.
Theorem guards :CsrPathRefReach.guards env s k.
Proof.
 intros j J R. exact (conj (S0 j J R) (proj2 (proj2 (reach j J R)))).
Qed.
Theorem history :CsrPathIqRatExact.history env s k.
Proof. exact (CsrPathIqRatAlign.counted _ _ _ _ L N P guards). Qed.
End Run.
End CsrPathIqLimitReach.
