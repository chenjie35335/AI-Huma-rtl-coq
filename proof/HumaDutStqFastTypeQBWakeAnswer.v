From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqDataForward.

From Huma Require Import HumaDutRobDoneIndex.
Import StqDataForward.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBWakeBroadcast HumaDutReadZero HumaDutBus HumaDutFrame.

From Huma Require Import HumaDutCsrPathIqPairSource HumaDutRobDoneOrigin HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqBusyAnswer HumaDutStqFastTypeQBWakeAlu
 HumaDutStqFastTypeQBWakePlans HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBHeldEnable
 HumaDutExAluEnable.
From Huma Require Import HumaDutStqFastTypeQBWakeCsr HumaDutStqFastTypeQBHeldClass.
From Huma Require Import HumaDutStqFastTypeQBWakeMul.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
From Huma Require Import HumaDutStateNextLocal.
From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWaiting
 HumaDutNpcDeepLdIqWakeAccount HumaDutPipelineWakeFinal HumaDutPipelineWakeAluSafe HumaDutPipelineJoint.
Module StqFastTypeQBWakeAnswer.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWaiting.
Import StqFastTypeQBWakeStart StqFastTypeQBWakeBroadcast StqFastTypeQBWakeCover
 WbRobRetained LoadLogic.
Definition alu_group st after (i:nat):=
 (8<=i<14)%nat /\ if Z.eq_dec (StqFastTypeQBWakeClass.category st (i-8)%nat) 6 then StqFastTypeQBWakeCsr.guard after else
 StqFastTypeQBHeldEnable.permitted after (StqFastTypeQBWakePlans.port (i-8)%nat).
Lemma choose_alu_group st after i : {alu_group st after i}+{~alu_group st after i}.
Proof.
 unfold alu_group,StqFastTypeQBHeldEnable.permitted.
 destruct (lt_dec i 8),(lt_dec i 14);try (right;intros [X _];lia).
 destruct (Z.eq_dec (StqFastTypeQBWakeClass.category st (i-8)%nat) 6);[unfold StqFastTypeQBWakeCsr.guard;
    destruct (flag after 89879), (flag after 236994), (flag after 52763);
    first [left;split;[lia|intuition congruence]|right;intuition congruence]|].
 destruct (flag after 89879), (flag after 236994),(flag after (ReadZero.id (ExAluEnable.overlap (StqFastTypeQBWakePlans.port (i-8)%nat))));
  first [left;split;[lia|intuition congruence]|right;intuition congruence].
Qed.
Definition alu_ready (s:nat->IFF) p i n :=
 alu_group (fst(s p)) (fst(s(S p))) i \/
 ((8<=i<14)%nat /\ StateNextLocal.in_window (fst(s(S(S p)))) n).
Lemma decide s p i n : {alu_ready s p i n}+{~alu_ready s p i n}.
Proof.
 unfold alu_ready. destruct (choose_alu_group (fst(s p)) (fst(s(S p))) i) as [X|X];[left;auto|].
 destruct (lt_dec i 8),(lt_dec i 14);try (right;intros [Y|[G _]];[contradiction|lia]).
 unfold StateNextLocal.in_window.
 match goal with |- context [?x < ?y] => destruct (Z_lt_dec x y) end;[left;right;split;[lia|assumption]|right;tauto].
Qed.
Definition mul_ready (s:nat->IFF) p n :=
 StateNextLocal.in_window (fst(s(S(S p)))) n \/
 (flag (fst(s p)) 53563=false /\ flag (fst(s(S p))) 53563=false).
Lemma decide_mul s p n : {mul_ready s p n}+{~mul_ready s p n}.
Proof.
 unfold mul_ready,StateNextLocal.in_window.
 match goal with |- context [?x < ?y] => destruct (Z_lt_dec x y) end;[left;auto|].
 destruct (flag (fst(s p)) 53563),(flag (fst(s(S p))) 53563);try (right;intuition congruence).
 left;right;auto.
Qed.
Definition handled (s:nat->IFF) p i n v :=
 alu_ready s p i n \/ ((i=6 \/ i=7)%nat /\ PipelineWakeFinal.safe s p n v) \/
 ((i=4 \/ i=5)%nat /\ mul_ready s p n).
Lemma choose s p i n v : {handled s p i n v}+{~handled s p i n v}.
Proof.
 unfold handled. cbv zeta.
 destruct (decide s p i n) as [A|A];[left;auto|].
 destruct (PipelineWakeFinal.choose s p n v) as [G|G].
 - destruct (Nat.eq_dec i 6),(Nat.eq_dec i 7);try (left;right;left;tauto);
    destruct (decide_mul s p n),(Nat.eq_dec i 4),(Nat.eq_dec i 5);intuition.
 - destruct (decide_mul s p n),(Nat.eq_dec i 4),(Nat.eq_dec i 5);intuition.
Qed.
Definition request (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 (~handled s p i n v -> fast (fst(s(S p))) v=true) /\ ((S p<k)%nat -> retained s p v).

Definition stripped (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 (~handled s p i n v -> (i<4 \/ 14<=i)%nat -> fast (fst(s(S p))) v=true) /\ ((S p<k)%nat -> retained s p v).

Lemma discharge s q v k :
 (forall n,owner s (S q) v n -> StateNextLocal.in_window (fst(s(S(S q)))) n) ->
 stripped s q v k -> request s q v k.
Proof.
 intros Active Free p n i P I F E A B D Past.
 destruct (Free p n i P I F E A B D Past) as [X Y]. split;[|exact Y].
 intros Not. apply X;[exact Not|].
 assert (InW:StateNextLocal.in_window (fst(s(S(S p)))) n).
 { destruct (Nat.eq_dec p q) as [->|Ne];[exact (Active _ A)|].
   exact (proj1 (proj2 (proj1 (proj1 (proj1 (Past (S(S p)) ltac:(lia))))))). }
 destruct (lt_dec i 4),(lt_dec i 14);try lia.
 exfalso. apply Not. destruct (lt_dec i 6).
 - right;right;split;[lia|left;exact InW].
 - destruct (lt_dec i 8).
   + right;left;split;[lia|left;exact InW].
   + left;right;split;[lia|exact InW].
Qed.
Theorem hit_port init env s t p n i v :
 DutTrace.legal init env s t -> covers env s t -> (0<p /\ S p<t)%nat -> ready env s (S p) t ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> handled s p i n v ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S p))) v.
Proof.
 intros L Cov P Run F E A HG.
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as Lp.
 pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 A))) as H.
 destruct (RobOrigin.back _ _ _ _ _ Lp (proj1 H)) as [R _].
 destruct HG as [Base|[[I C]|[I G]]].
 2: { destruct (Run (S p) ltac:(lia)) as [Power Cl].
      exact (PipelineWakeFinal.hit_port _ _ _ _ _ _ i v L (proj1 Cov) P I F E A Power Cl C). }
 2: { assert (OK:StqFastTypeQBWakeMul.eligible init env s p v).
      { destruct G as [Win|M];[right|left;exact M].
        split;[apply (prefix init env s t (S(S p)) L);lia|].
        split;[apply (PipelineJoint.plain s t (S(S p)) (proj1 Cov));lia|].
        destruct (Run (S p) ltac:(lia)) as [Power Cl].
        split;[exact Power|]. split;[exact Cl|]. exists n. exact (conj A Win). }
      rewrite <-E in OK|-*. destruct I as [->| ->].
      - exact (StqFastTypeQBWakeMul.hit_port _ _ _ _ false Lp (proj1 P) R F OK).
      - exact (StqFastTypeQBWakeMul.hit_port _ _ _ _ true Lp (proj1 P) R F OK). }
 assert (Y:alu_group (fst(s p)) (fst(s(S p))) i).
 { destruct Base as [X|[J Win]];[exact X|]. split;[exact J|].
   destruct (Run (S p) ltac:(lia)) as [Power Cl].
   replace i with (8+(i-8))%nat in F,E by lia.
   exact (PipelineWakeAluSafe.permitted init env s p n (i-8)%nat v
     (prefix _ _ _ _ (S(S p)) L ltac:(lia)) (PipelineJoint.plain _ _ (S(S p)) (proj1 Cov) ltac:(lia))
     ltac:(lia) ltac:(lia) F E A Power Cl Win). }
 destruct Y as [J G].
 set (l:=(i-8)%nat) in *. assert (W:i=(8+l)%nat) by (unfold l;lia).
 rewrite W in F,E. rewrite <-E.
 destruct (Z.eq_dec (StqFastTypeQBWakeClass.category (fst(s p)) l) 6) as [D|D];[|exact (StqFastTypeQBWakeAlu.fast_port init env s p l Lp R ltac:(lia) F D G)].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d V].
 destruct (StqFastTypeQBWakeAlu.classify _ _ l V ltac:(lia) F) as [A0|[Z _]].
 - change (StqFastTypeQBHeldClass.lane_bit 81794 (StqFastTypeQBWakeClass.category (fst(s p)) l)=1) in A0.
   rewrite D in A0. discriminate.
 - rewrite Z in F,D|-*. exact (StqFastTypeQBWakeCsr.fast_port init env s p Lp R F D G).
Qed.
Lemma prepared init env s t q v k :
 DutTrace.legal init env s t -> covers env s t -> (0<q /\ S q<t)%nat ->
 request s q v k -> NpcDeepLdIqBusyAnswer.linked env t s q v k.
Proof.
 intros L C Q T p n i P I F E A B D Run Past.
 destruct (T p n i P I F E A B D Past) as [X Y]. split;[|exact Y].
 destruct (choose s p i n v) as [HG|U];[|exact (X U)].
 exact (StqFastTypeQBWakeWitness.fast _ _ (hit_port init env s t p n i v L C ltac:(lia) Run F E A HG)).
Qed.
Theorem reduce init env s t a q k v :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat -> 0<v<128 ->
 ready env s a t -> request s q v k -> NpcDeepLdIqWakeAccount.response s a v q k.
Proof.
 intros L C T V R Req n O [[-> [A X]]|[(i&I&F&E) W]] D.
 - exact (NpcDeepLdIqBusyAnswer.asleep_linked init env s t a k v n L C ltac:(lia) V R A O X D
    (prepared init env s t a v k L C ltac:(lia) Req)).
 - exact (prepared init env s t q v k L C ltac:(lia) Req q n i ltac:(lia) I F E O ltac:(lia) D
    ltac:(intros b T0;apply R;lia) ltac:(intros y Y;replace y with (S q) by lia;exact O)).
Qed.
End StqFastTypeQBWakeAnswer.
