From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutRobDoneIndex.
From Huma Require Import HumaDutMatchDecodeBus HumaDutWbRobEnqueue.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRob.

From Huma Require Import HumaDutGprIqOneHot.
From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqOneHot.
From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldOneIssue
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLifeWindow HumaDutRobDoneRecovery.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldLong.

From Huma Require Import HumaDutRobDoneGrant HumaDutRobDoneOccupancy.
Module StqFastTypeQBHeldSpan.
Import ReadZero GprIqOneHot CsrPathRowLaunch.
Lemma present d st l : observed d st -> (l<6)%nat -> flag st (emit l)=true ->
 flag st 32689=true.
Proof.
 intros H J. destruct (wires l J) as (O & P & R & V & A & I & B & K & C & U & F ).
 set (p:=lane l) in *.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 (GprIqOneHot.cert _ J))) as X.
 set (x:=word st (id (source l))) in *. destruct X as [X Y].
 assert (Z0:PhysicalGuard.read d st (id (nz p)) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ O). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in Y. rewrite Y.
   change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^64)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R Z0 (tap_bit _ _ H _ _ _ P)) as R0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ A R0 (tap_bit _ _ H _ _ _ V)) as A0.
 destruct (good_tap d st H 1 _ ltac:(lia) I) as [L E].
 destruct (bool1 _ L) as [v Q]. rewrite Q in E.
 assert (B0:PhysicalGuard.read d st (id (b p))
   (negb (x=?0) && flag st 32689 && flag st (id (avail p)) && v)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,la,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in A0. rewrite A0. cbn [ReadZero.id].
   destruct (negb (x=?0) && flag st 32689 && flag st (id (avail p))),v;reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K) B0) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 change (flag st (id (last p))=true -> flag st 32689=true).
 rewrite (ReadRoute.bit_value _ _ _ _ F0),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 tauto.
Qed.
Lemma ordinary d st l : observed d st -> (l<6)%nat -> flag st (emit l)=true ->
 flag st 89879=false /\ flag st 57664=false.
Proof.
 intros H J X. pose proof (present _ _ _ H J X) as E.
 pose proof (CsrIrq.lor _ _ H 94051 288 73 89879 236994 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as T.
 pose proof (RobGrant.logical_not _ _ H 32689 295 78 94051 _ ltac:(vm_compute;reflexivity) T) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),negb_true_iff,orb_false_iff in E.
 split;[exact (proj1 E)|]. exact (RobOccupancy.ordinary _ _ H (proj2 E)).
Qed.

Import CsrPathRowIssue WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus StqFastTypeQBHeldBefore StqFastTypeQBHeldLong.
Definition singular (s:nat->IFF) j n u k :=
 forall p,(k<p<j)%nat -> WbRob.enabled (fst(s p)) (win u)=true ->
 WbRob.rob_idx (fst(s p)) (win u)=Z.of_nat n -> emission s p n k u -> False.
Definition protected (s:nat->IFF) j n k :=
 forall p,(k<p<j)%nat -> flag (fst(s p)) 89879=false /\ NpcDeepLifeWait.survives (fst(s p)) n.
Theorem span init env s j n u k :
 DutTrace.legal init env s j -> (0<k<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 start s j n u k -> fresh s k u -> RobRecover.live (fst(s k)) n ->
 Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true ->
 issued s j n -> isolated env s j -> singular s j n u k -> protected s j n k ->
 unallocated s k j n /\ (powered (env j)=true -> RobRecover.live (fst(s j)) n /\
 Z.testbit (RobIndex.phy_pending (fst(s j)) n) 0=true).
Proof.
 intros L K N U [_ [E [Y H]]] Fr Liv Pend X O D R.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ _ _ Lk (proj1 K) U E) as (t&m&[i [I _]]&F&A&G&_).
 destruct (Frame.at_edge _ _ _ _ Lk) as [d B].
 pose proof (ordinary _ _ _ B U E) as [I0 I1].
 assert (T:WbRobNonzero.allocated_lane s k n t m).
 { pose proof (proj1 (proj1 I)) as M.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) Lk ltac:(lia))) as [h V].
   assert (W:WbRobEnqueue.targets (fst(s(S t))) n m) by exact (conj A (eq_trans (eq_sym G) Y)).
   split;[|exact W]. split;[exact M|]. split;[exact (proj1 (WbRobEnqueue.selected _ _ _ _ V N W))|].
   specialize (Fr t i I). rewrite Y,Nat2Z.id in Fr. exact Fr. }
 assert (Z:forall p,(k<=p<=j)%nat -> unallocated s k p n /\ (powered (env p)=true ->
    RobRecover.live (fst(s p)) n /\ Z.testbit (RobIndex.phy_pending (fst(s p)) n) 0=true)).
 { induction p as [|p IH];intros P;[lia|].
   destruct (Nat.eq_dec k (S p)) as [Q|Q].
   { rewrite <- Q. split;[intros x x0;lia|intros;auto]. }
   destruct (IH ltac:(lia)) as [Prev Live].
   pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as M.
   pose proof (H p ltac:(lia)) as W0.
   pose proof (power _ _ _ _ (DutEdge.previous _ _ _ _ M) W0) as P0.
   destruct (Live P0) as [V W].
   pose proof (NpcDeepLifeWindow.occupied init env s p n M ltac:(lia) V N) as Re.
   split.
   - intros y C. destruct (Nat.eq_dec y p) as [->|C0];[exact Re|apply Prev;lia].
   - intro Power. assert (G0:flag (fst(s p)) 89879=false /\ NpcDeepLifeWait.survives (fst(s p)) n).
     { destruct (Nat.eq_dec k p) as [<-|D0];[split;[exact I0|unfold NpcDeepLifeWait.survives;rewrite I1;discriminate]|apply R;lia]. }
     split.
     + apply (NpcDeepLifeWindow.advance _ _ _ _ _ M (conj P0 (proj1 G0)) V).
       apply (NpcDeepLifeWait.retained _ _ _ _ _ M (conj P0 (proj1 G0)) Power (proj2 G0)).
       intro ZZ. rewrite ZZ,Z.bits_0 in W. discriminate.
     + destruct (Z.testbit (RobIndex.phy_pending (fst(s(S p))) n) 0) eqn:L0;[reflexivity|]. exfalso.
       destruct (WbRobFall.step _ _ _ _ _ M N W0 Re W L0) as [(w&l&r&H0&En&Idx)|C].
       * destruct (StqFastTypeQBHeldRelay.lookup _ _ _ H0) as [v [B0 [-> _]]].
         destruct (X p v ltac:(lia) B0 En Idx) as (y&Ya&Yb).
         assert (A0:emission s p n k u) by (split;[lia|exact (conj U (conj E (conj Y (conj Fr Prev))))]).
         destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ M) N Ya A0) as [-> ->].
         exact (D p ltac:(lia) En Idx A0).
       * refine (O p n t m ltac:(lia) _ F N (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ M) P0) C).
         destruct T as [[a [b c]] h]. split;[|exact h]. split;[lia|]. split;[exact b|].
         intros y Y0. destruct (Nat.lt_ge_cases y k);[apply c|apply Prev];lia. }
 exact (Z j ltac:(lia)).
Qed.
End StqFastTypeQBHeldSpan.
