From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluEnable.

From Huma Require Import HumaDutStqFastTypeQBHeldClass.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBHeldEnable
 HumaDutStqDataForward.
From Huma Require Import HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBWakePortAlu HumaDutStqFastTypeQBWakeEmit
 HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldReady.
From Huma Require Import HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBWakeClassMask HumaDutStqFastTypeQBWakeChoice.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
Module StqFastTypeQBWakeAlu.
Import StatusBits ExAluEnable StqFastTypeQBHeldClass StqFastTypeQBHeldDecode StqFastTypeQBWakePlans
 StqFastTypeQBWakeClass StqFastTypeQBWakeEmit StqFastTypeQBWakeChoice.
Lemma classify d st l : observed d st -> (l<6)%nat -> flag st (id (ack l))=true ->
 ok st l \/ (l=O /\ category st l=6).
Proof.
 intros H I E. unfold ok.
 pose proof (StqFastTypeQBHeldReady.ready _ _ _ H I (launch _ _ _ H I E)) as J.
 destruct (short _ _ _ H I E) as [X [Y U]].
 destruct (StqFastTypeQBWakeClassMask.narrow _ _ _ H I) as (n&[N V]&B&D).
 destruct (pins _ I) as [W A].
 pose proof (checked _ I) as C. pose proof (proj1 (circuit _ I)) as P.
 destruct (Z.eq_dec (lane_bit 81794 (which st (port l))) 1) as [L0|L0];[left;exact L0|].
 assert (C0:{l=O /\ category st l=6}+{~(l=O /\ category st l=6)}) by (destruct (Nat.eq_dec l O),(Z.eq_dec (category st l) 6);[left|right|right|right];tauto).
 destruct C0 as [G|G];[right;exact G|].
 assert (K:Z.land n (hot (category st l))=0).
 { destruct (Z.eq_dec (category st l) 6) as [F|F];[rewrite F;apply D;tauto|exact (admitted _ _ B X Y U F L0)]. }
 exfalso. apply (proj2 (not_false_iff_true _) J).

 unfold category in K. set (p:=port l) in *. set (w:=checkbits l) in *.
 assert (T:0<=hot (which st p)<2^17) by (apply (StatusBits.bound _ _ 1 16);lia).
 pose proof (hot_ok _ _ _ _ H P C) as Q.
 assert (Z:rd d st (id w)=value 17 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ W).
   apply Pack.resize_same;[lia|lia|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite V,Q.
   change (value 17 (Z.land ((n mod 2^17) mod 2^17) ((hot (which st p) mod 2^17) mod 2^17))=value 17 0).
   rewrite !Z.mod_mod,(Z.mod_small _ _ N),(Z.mod_small _ _ T),K by lia. reflexivity. }
 apply (ReadRoute.bit_value d st _ false).
 apply (Frame.compute _ _ H _ _ _ _ _ _ A).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Z. rewrite Z. reflexivity.
Qed.
Lemma issue d st l : observed d st -> (l<6)%nat -> flag st (id (ack l))=true ->
 category st l<>6 -> flag st (id (fire (port l)))=true.
Proof.
 intros H I E D. apply (fired _ _ _ H I E).
 destruct (classify _ _ _ H I E);tauto.
Qed.
Theorem fast_port init env s q l :
 DutTrace.legal init env s (S q) -> DutTrace.signal (env q) reset_n_id 1 1 ->
 (l<6)%nat -> flag (fst(s q)) (id (ack l))=true ->
 category (fst(s q)) l<>6 -> StqFastTypeQBHeldEnable.permitted (fst(s(S q))) (port l) ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S q))) (pick (fst(s q)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane (8+l)))).
Proof.
 intros L R I A D G.
 destruct (Frame.at_edge _ _ _ _ L) as [e H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d V].
 exact (StqFastTypeQBWakePortAlu.sent_port _ _ _ _ (PrfEdge.running _ _ _ _ L R) H I A (issue _ _ _ V I A D) G).
Qed.
Theorem fast init env s q l :
 DutTrace.legal init env s (S q) -> DutTrace.signal (env q) reset_n_id 1 1 ->
 (l<6)%nat -> flag (fst(s q)) (id (ack l))=true ->
 category (fst(s q)) l<>6 -> StqFastTypeQBHeldEnable.permitted (fst(s(S q))) (port l) ->
 StqDataForward.fast (fst(s(S q))) (pick (fst(s q)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane (8+l))))=true.
Proof.
 intros H0 H1 H2 H3 H4 H5. apply StqFastTypeQBWakeWitness.fast.
 exact (fast_port _ _ _ _ _ H0 H1 H2 H3 H4 H5).
Qed.
End StqFastTypeQBWakeAlu.
