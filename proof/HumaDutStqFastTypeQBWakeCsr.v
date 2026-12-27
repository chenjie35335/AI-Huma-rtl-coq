From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutArbKill HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast HumaDutStqDataForward.
From Huma Require Import HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBWakePortAlu HumaDutStqFastTypeQBWakeEmit.
From Huma Require Import HumaDutStqFastTypeQBWakeClass HumaDutCsrNormalIssue HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotFields HumaDutCsrNormalBuffer HumaDutCsrPathDstSlot.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
Module StqFastTypeQBWakeCsr.
Import CsrNormalSlotFields CsrNormalSlotMux LoadLogic Select.
Definition guard st:=flag st 89879=false /\ (flag st 236994=true -> flag st 52763=false).
Lemma capture st ex : PrfEdge.timing st ex -> load st=true -> flag ex 236702=true.
Proof.
 intros (d&a&H&_&R&J&U) A.
 change (PhysicalGuard.read d st 2 true) in R.
  pose proof (tap_bit _ _ H 52777 509 441 ltac:(vm_compute;auto)) as L.
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y.
  pose proof (CsrIrq.land _ _ H 52779 356 151 52768 52778 _ _ ltac:(vm_compute;reflexivity)
    Y (tap_bit _ _ H 52778 355 260 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.lor _ _ H 52780 511 481 52779 52777 _ _ ltac:(vm_compute;reflexivity) P L) as V.
  assert (T:good d st 1 (node 52780)
    (Z.b2z (flag st 52768 && flag st 52778 || load st))).
  { split;[destruct (flag st 52768 && flag st 52778 || load st);cbn;lia|exact V]. }
  assert (Z0:good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H 329599 513 552 1 2 (node 52780) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as X.
  pose proof (CsrNormalBuffer.sample d st H a ex 236702 1 329599 849 730 513 552 _ J U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X) as W.

 rewrite A,orb_true_r in W. unfold flag. rewrite W. reflexivity.
Qed.
Lemma allow d ex : observed d ex -> flag ex 236702=true -> guard ex ->
 word ex 236676=1 -> flag ex 34853=true.
Proof.
 intros H E [F B] W.
 pose proof (tap_bit _ _ H 236702 849 730 ltac:(vm_compute;auto)) as V. rewrite E in V.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as M. rewrite F in M.
 pose proof (ArbKill.invert _ _ H 53168 288 67 _ _ ltac:(vm_compute;reflexivity) M) as N.
 pose proof (CsrIrq.land _ _ H 52765 295 38 236702 53168 _ _ ltac:(vm_compute;reflexivity) V N) as L.
 pose proof (CsrIrq.land _ _ H 52764 105 896 236994 52763 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) (tap_bit _ _ H 52763 100 106 ltac:(vm_compute;auto))) as K.
 assert (Z:flag ex 236994 && flag ex 52763=false) by (destruct (flag ex 236994);[apply B|];reflexivity).
 rewrite Z in K.
 pose proof (ArbKill.invert _ _ H 52767 110 376 _ _ ltac:(vm_compute;reflexivity) K) as O.
 pose proof (CsrIrq.land _ _ H 52768 296 94 52765 52767 _ _ ltac:(vm_compute;reflexivity) L O) as P.
 pose proof (tap_bit _ _ H 236676 849 704 ltac:(vm_compute;auto)) as Y.
 assert (D:flag ex 236676=true) by (unfold flag;now rewrite W). rewrite D in Y.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 34853 296 934 52768 236676 _ _ ltac:(vm_compute;reflexivity) P Y)).
Qed.
Theorem fast_port init env s q :
 DutTrace.legal init env s (S q) -> DutTrace.signal (env q) reset_n_id 1 1 ->
 flag (fst(s q)) (id (StqFastTypeQBWakePlans.ack O))=true ->
 StqFastTypeQBWakeClass.category (fst(s q)) O=6 -> guard (fst(s(S q))) ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S q))) (pick (fst(s q)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane 8))).
Proof.
 intros L R A D G. destruct (Frame.at_edge _ _ _ _ L) as [e H].
 pose proof (PrfEdge.running _ _ _ _ L R) as T.
 pose proof T as (d&a&V&_&W&J&U).
 pose proof (StqFastTypeQBWakeEmit.launch _ _ O V ltac:(lia) A) as X.
 pose proof (proj2 (StqFastTypeQBWakePortAlu.launched _ _ O V ltac:(lia) A)) as E.
 assert (P:load (fst(s q))=true).
 { rewrite (CsrNormalIssue.accepted _ _ V). unfold CsrNormalIssue.handshake.
   change (flag (fst(s q)) 52775=true) in X. change (incoming (fst(s q)) 0 5=6) in D.
   rewrite X,D. reflexivity. }
 destruct (CsrPathDstSlot.data _ _ _ _ V J U W) as [Y Z]. rewrite P in Y,Z.
 change (incoming (fst(s q)) 126 1=1) in E. rewrite E in Y.
 pose proof (allow _ _ H (capture _ _ T P) G Y) as O.
 exists 24%nat. split;[lia|].
 change (flag (fst(s(S q))) 34853 && (word (fst(s(S q))) 236677=?incoming (fst(s q)) 158 7)=true).
 now rewrite O,Z,Z.eqb_refl.
Qed.
Theorem fast init env s q :
 DutTrace.legal init env s (S q) -> DutTrace.signal (env q) reset_n_id 1 1 ->
 flag (fst(s q)) (id (StqFastTypeQBWakePlans.ack O))=true ->
 StqFastTypeQBWakeClass.category (fst(s q)) O=6 -> guard (fst(s(S q))) ->
 StqDataForward.fast (fst(s(S q))) (pick (fst(s q)) 7 (StqFastTypeQBWakeBroadcast.tag (StqFastTypeQBWakeBroadcast.lane 8)))=true.
Proof.
 intros H0 H1 H2 H3 H4. apply StqFastTypeQBWakeWitness.fast.
 exact (fast_port _ _ _ _ H0 H1 H2 H3 H4).
Qed.
End StqFastTypeQBWakeCsr.
