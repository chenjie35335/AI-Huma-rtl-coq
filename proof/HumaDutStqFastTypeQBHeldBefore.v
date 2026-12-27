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

Module StqFastTypeQBHeldBefore.
Import CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus.
Lemma power init env s j : DutTrace.legal init env s j ->
 flag (fst(s j)) PhysicalGuard.running=true -> powered (env j)=true.
Proof.
 intros L Y. destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H X]].
 pose proof (proj2 (Retire.reset_path _ _ _ H X)) as R.
 destruct (powered (env j));[reflexivity|].
 unfold flag,word in Y. rewrite R in Y. discriminate.
Qed.
Lemma earlier init env s k j n u t m v l :
 DutTrace.legal init env s k -> (j<=k)%nat -> (n<128)%nat -> (u<6)%nat ->
 route s t m k u -> WbRobNonzero.allocated_lane s j n t m ->
 emission s j n v l -> (v<j)%nat -> False.
Proof.
 intros L J N U [i [A B]] T [V [R [E [Y [F P]]]]] X.
 pose proof (prefix _ _ _ _ j L J) as Q.
 destruct (StqFastTypeQBHeldDuo.identify _ _ _ _ _ _ _ Q V N R E Y F P) as (d&b&H&Fit&p&W&I).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Q H T) as [-> ->].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 (proj1 T));lia))) as [w D].
 pose proof (StqFastTypeQBHeldPlace.unique _ _ D _ _ _ Fit
    (proj1 (proj2 (proj1 W))) (proj1 (proj2 (proj1 A))) I B) as Z.
 subst i. exact (StqFastTypeQBHeldOneIssue.earlier init env s v k l u t p L ltac:(lia) R U E W A).
Qed.
Definition active (s:nat->IFF) t m q n :=
 WbRobNonzero.allocated_lane s q n t m /\ RobRecover.live (fst(s q)) n /\
 Z.testbit (RobIndex.phy_pending (fst(s q)) n) 0=true.
Definition isolated (env:nat->State) (s:nat->IFF) j :=
 forall q n t m, (q<j)%nat -> WbRobNonzero.allocated_lane s q n t m ->
 StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true -> (n<128)%nat ->
 DutTrace.signal (env q) reset_n_id 1 1 -> ~WbRobLoadFire.claims (fst(s q)) n.
Definition safe (s:nat->IFF) k n u :=
 forall t m q, route s t m k u -> (S(S t)<=q<k)%nat -> active s t m q n ->
 NpcDeepLifeWait.survives (fst(s q)) n.
Definition issued (s:nat->IFF) k n :=
 forall q u, (0<q<k)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
 exists v, emission s q n v u /\ (v<q)%nat.
Theorem before init env s k u n :
 DutTrace.legal init env s k -> (0<k)%nat -> (u<6)%nat -> (n<128)%nat ->
 flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
 powered (env k)=true -> isolated env s k -> safe s k n u -> issued s k n ->
 fresh s k u /\ RobRecover.live (fst(s k)) n /\ Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true.
Proof.
 intros L K U N E Y P O S0 X.
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ _ _ L K U E) as (t&m&B&F&A&G&R).
 pose proof B as [i [I Z]]. pose proof (proj1 (proj1 I)) as T.
 assert (H:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A (eq_trans (eq_sym G) Y)).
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
         -- exact (S0 t m p B ltac:(lia) (conj A0 (conj V W))).
         -- intro ZZ. rewrite ZZ,Z.bits_0 in W. discriminate.
       * destruct (Z.testbit (RobIndex.phy_pending (fst(s(S p))) n) 0) eqn:L0;[reflexivity|]. exfalso.
         destruct (WbRobFall.step _ _ _ _ _ M N W0 Re W L0) as [(w&l&r&H0&En&Idx)|C].
         -- destruct (StqFastTypeQBHeldRelay.lookup _ _ _ H0) as [v [B0 [-> _]]].
            destruct (X p v ltac:(lia) B0 En Idx) as (y&Ya&Yb).
            exact (earlier init env s k p n u t m y v L ltac:(lia) N U B A0 Ya Yb).
         -- exact (O p n t m ltac:(lia) A0 F N (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ M) P0) C). }
 destruct (D k ltac:(lia)) as [[[a [b c]] _] V].
 split;[|exact V]. destruct (StqFastTypeQBHeldSerial.current init env s k k n u t i L ltac:(split;[exact K|apply Nat.le_refl]) U I E Y c)
  as (_&_&_&_&f&_). exact f.
Qed.
End StqFastTypeQBHeldBefore.
