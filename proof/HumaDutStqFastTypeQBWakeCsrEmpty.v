From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutRobDoneIndex.
From Huma Require Import HumaDutMatchDecodeBus HumaDutStqWrite HumaDutWbRobEnqueue.

From Huma Require Import HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRob.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqRequest.
From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldDuo HumaDutStqFastTypeQBHeldPlace HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSerial HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow HumaDutRobDoneRecovery.


From Huma Require Import HumaDutStqFastTypeQBWakeCsrResident HumaDutStqFastTypeQBHeldBefore
 HumaDutStqFastTypeQBHeldClear HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutPipelineCoverage HumaDutPipelineJoint HumaDutNpcDeepLdIqReturn HumaDutFrontRetired
 HumaDutRobDoneDispatch HumaDutRobDoneBase HumaDutCsrPathRowReady HumaDutStqDataTag.
Module StqFastTypeQBWakeCsrEmpty.
Import WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus
 StqFastTypeQBHeldBefore StqFastTypeQBWakeCsrResident StqDataTag.
Lemma earlier init env s k j n i t m v l :
 DutTrace.legal init env s k -> (j<=k)%nat -> (n<128)%nat ->
 row env s k i t m -> WbRobNonzero.allocated_lane s j n t m ->
 emission s j n v l -> (v<j)%nat -> False.
Proof.
 intros L J N [[T0 [I U]] [V0 [B _]]] T [V [R [E [Y [F P]]]]] X.
 pose proof (prefix _ _ _ _ j L J) as Q.
 destruct (StqFastTypeQBHeldDuo.identify _ _ _ _ _ _ _ Q V N R E Y F P) as (d&b&H&Fit&p&W&Z).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Q H T) as [-> ->].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [w D].
 pose proof (StqFastTypeQBHeldPlace.unique _ _ D _ _ _ Fit
    (proj1 (proj2 (proj1 W))) I Z B) as G.
 subst p. pose proof (proj1 (proj1 W)) as S0.
 pose proof (retained _ _ _ v _ i L ltac:(lia) I V0 (fun q M=>U q ltac:(lia))) as K.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ v L ltac:(lia))) as [a A].
 rewrite (StqFastTypeQBHeldClear.clear_set _ _ _ _ A R I E (proj2 (proj2 W))) in K. discriminate.
Qed.
Lemma pending init env s k i t m n :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> powered (env k)=true ->
 row env s k i t m -> (n<128)%nat -> RobDispatch.index (fst(s(S t))) m=Z.of_nat n ->
 active s t m k n.
Proof.
 intros L B P Row N Y.
 pose proof (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))) as Lx.
 pose proof (proj1 (NpcDeepLdIqReturn.maintained _ _ _ _ L B Lx)) as R0.
 pose proof (NpcDeepLdIqReturn.isolate _ _ _ _ L B R0) as O.
 pose proof (NpcDeepLdIqReturn.previous _ _ k _ R0 ltac:(lia) N) as X.
 pose proof (fun q=>StqFastTypeQBWakeCsrResident.safe _ _ _ _ _ _ _ q _ L N B (FrontRetired.pending _ _ _ _ L B) Row) as S0.
 pose proof Row as [[T _] [_ [_ [_ [F [A R]]]]]].
 assert (H:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A Y).
 assert (D:forall q,(S(S t)<=q<=k)%nat -> active s t m q n).
 { intros q. induction q as [q IH] using (well_founded_induction lt_wf). intros Q.
   pose proof (prefix _ _ _ _ q L (proj2 Q)) as M.
   destruct (Nat.eq_dec q (S(S t))) as [->|J].
   - destruct (R (S t) ltac:(lia)) as [P0 [V W]].
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d C].
     pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ C N H)) as Y0.
     split;[split;[split;[lia|split;[exact Y0|intros p p0;lia]]|exact H]|].
     split;[exact (NpcDeepLifeWindow.inserted init env s (S t) n M (conj P0 V) N Y0)|].
     exact (StqFastTypeQBHeldArrival.pending init env s t m n M N H W F).
   - destruct q as [|p];[lia|].
     pose proof (IH p ltac:(lia) ltac:(lia)) as D. destruct D as [A0 [V W]].
     destruct (R p ltac:(lia)) as [P0 [G0 W0]].
     pose proof (NpcDeepLifeWindow.occupied init env s p n M ltac:(lia) V N) as Re.
     split.
     + destruct A0 as [[a [b c]] h]. split;[|exact h]. split;[lia|]. split;[exact b|].
       intros r B0. destruct (Nat.eq_dec r p) as [->|Z0];[exact Re|apply c;lia].
     + split.
       * apply (NpcDeepLifeWindow.advance _ _ _ _ _ M (conj P0 G0) V).
         apply (NpcDeepLifeWait.retained _ _ _ _ _ M (conj P0 G0)).
         -- destruct (Nat.eq_dec (S p) k) as [->|B0];[exact P|exact (proj1 (R (S p) ltac:(lia)))].
         -- exact (S0 p ltac:(lia) A0).
         -- intro ZZ. rewrite ZZ,Z.bits_0 in W. discriminate.
       * destruct (Z.testbit (RobIndex.phy_pending (fst(s(S p))) n) 0) eqn:L0;[reflexivity|]. exfalso.
         destruct (WbRobFall.step _ _ _ _ _ M N W0 Re W L0) as [(w&l&r&H0&En&Idx)|C].
         -- destruct (StqFastTypeQBHeldRelay.lookup _ _ _ H0) as [v [B0 [-> _]]].
            destruct (X p v ltac:(lia) B0 En Idx) as (y&Ya&Yb).
            exact (earlier init env s k p n i t m y v L ltac:(lia) N Row A0 Ya Yb).
         -- exact (O p n t m ltac:(lia) A0 F N (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ M) P0) C). }

 exact (D k ltac:(lia)).
Qed.
Theorem vacant init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 powered (env k)=true -> Done.count (fst(s k))=0 ->
 forall i,(i<64)%nat -> CsrPathRowReady.live (fst(s k)) i=false.
Proof.
 intros L N K P X i I. destruct (CsrPathRowReady.live (fst(s k)) i) eqn:V;[|reflexivity].
 destruct (origin _ _ _ _ _ L K I V) as (t&m&W).
 set (r:=RobDispatch.index (fst(s(S t))) m).
 assert (H:0<=r<128) by (unfold r,RobDispatch.index;apply Z.mod_pos_bound;lia).
 destruct (pending _ _ _ _ _ _ _ (Z.to_nat r) L N P W ltac:(lia) (eq_sym (Z2Nat.id r ltac:(lia)))) as [_ [[y [Q _]] _]]. lia.
Qed.
End StqFastTypeQBWakeCsrEmpty.
