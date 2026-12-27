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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutRobDoneGrant HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount.
Import MatchDecodeBus.
From Huma Require Import HumaDutMatchPipeEdge.
Module NpcDeepJalFaCancel.
Section Path.
Variables d st:State.
Hypothesis H:observed d st.
Lemma idle : cut (word st 330822) 6 3 <> 4 \/ phase st=4.
Proof.
  set (b:=Cat (Cat (Wire 3 (Tap 261673 3 None 866 1110)) (Wire 1 (Tap 261663 1 None 866 1100)))
    (Cat (Wire 4 (Tap 261662 4 None 866 1099)) (Wire 1 (Tap 261669 1 None 866 1106)))).
  assert (D:valid b) by (vm_compute;repeat constructor;discriminate).
  pose proof (evaluate _ _ b H D) as E.
  pose proof (evaluate _ _ (Cat (Wire 4 (Tap 158861 4 None 190 123)) (Zero 1)) H
    ltac:(vm_compute;repeat constructor;discriminate)) as Y.
  assert (Z3:good d st 4 (RV.lit 4 3) 3) by (split;[cbn;lia|reflexivity]).
  assert (G:good d st 9 (join 9 5 (RV.lit 4 3) (join 5 1 (node 158861) (RV.lit 1 0)))
    (parts 3 (parts (word st 158861) 0 4 1) 4 5)).
  { split; [exact (range _ _ 4 5 ltac:(lia) ltac:(lia))|].
    exact (join_value _ _ 4 5 _ _ _ _ ltac:(lia) ltac:(lia) (proj2 Z3) (proj2 Y)). }
  pose proof (mux d st H 330822 482 379 9 158877
    (join 9 5 (RV.lit 4 3) (join 5 1 (node 158861) (RV.lit 1 0))) (expr b) _ _ (val st b)
    ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 158877 480 4 ltac:(vm_compute;auto)) G E) as X.
  rewrite (WalkBare.measured _ _ H 330822 9 482 379 _ ltac:(vm_compute;auto) X).
  destruct (flag st 158877).
  { left. pose proof (proj1 (PhysicalPc.get _ _ H 158861 4 190 123 ltac:(vm_compute;auto))) as V.
    change (0<=word st 158861<16) in V. remember (word st 158861) as z.
    destruct (Z.eq_dec z 0) as [->|];[discriminate|].
    destruct (Z.eq_dec z 1) as [->|];[discriminate|].
    destruct (Z.eq_dec z 2) as [->|];[discriminate|].
    destruct (Z.eq_dec z 3) as [->|];[discriminate|].
    destruct (Z.eq_dec z 4) as [->|];[discriminate|].
    destruct (Z.eq_dec z 5) as [->|];[discriminate|].
    destruct (Z.eq_dec z 6) as [->|];[discriminate|].
    destruct (Z.eq_dec z 7) as [->|];[discriminate|].
    destruct (Z.eq_dec z 8) as [->|];[discriminate|].
    destruct (Z.eq_dec z 9) as [->|];[discriminate|].
    destruct (Z.eq_dec z 10) as [->|];[discriminate|].
    destruct (Z.eq_dec z 11) as [->|];[discriminate|].
    destruct (Z.eq_dec z 12) as [->|];[discriminate|].
    destruct (Z.eq_dec z 13) as [->|];[discriminate|].
    destruct (Z.eq_dec z 14) as [->|];[discriminate|].
    destruct (Z.eq_dec z 15) as [->|];[discriminate|].
    lia. }
  assert (S:cut (val st b) 6 3 = phase st).
  { exact (slice _ _ b 6 3 (Some (Tap 261673 3 None 866 1110))
      H D ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). }
  rewrite S. lia.
Qed.
Lemma busy : cut (word st 330797) 1 3 <> 4 \/ phase st=4.
Proof.
  pose proof (WalkStop.eq _ _ H 330682 14 177 4 ltac:(lia) ltac:(vm_compute;reflexivity)) as C.
  pose proof (tap_bit _ _ H 158887 162 394 ltac:(vm_compute;auto)) as T.
  assert (Z0:good d st 4 (RV.lit 4 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (mux d st H 330803 190 124 4 158887 (RV.lit 4 0) (node 330806)
    _ _ (word st 330806) ltac:(vm_compute;reflexivity) ltac:(lia) T Z0
    (PhysicalPc.get d st H 330806 4 167 114 ltac:(vm_compute;auto))) as X.
  pose proof (mux d st H 330797 191 109 4 330682 (RV.lit 4 0) (node 330803)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) C Z0 X) as Y.
  rewrite (WalkBare.measured _ _ H 330797 4 191 109 _ ltac:(vm_compute;auto) Y).
  destruct (phase st =? 4),(flag st 158887);try (left;discriminate).
  set (b:=Cat (Wire 3 (Tap 330809 3 None 131 163)) (Wire 1 (Tap 261663 1 None 866 1100))).
  assert (D:valid b) by (vm_compute;repeat constructor;discriminate).
  assert (G:good d st 4 (RV.lit 4 6) 6) by (split;[cbn;lia|reflexivity]).
  pose proof (mux _ _ H 330806 167 114 4 158884 (RV.lit 4 6) (expr b) _ _ (val st b)
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 158884 162 393 ltac:(vm_compute;auto)) G (evaluate _ _ b H D)) as R.
  rewrite (WalkBare.measured _ _ H 330806 4 167 114 _ ltac:(vm_compute;auto) R).
  destruct (flag st 158884);[left;discriminate|].
  rewrite (slice _ _ b 1 3 (Some (Tap 330809 3 None 131 163)) H D ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
  assert (Z2:good d st 3 (RV.lit 3 2) 2) by (split;[cbn;lia|reflexivity]).
  pose proof (mux _ _ H 330809 131 163 3 158910 (RV.lit 3 2) (node 261673) _ _ (word st 261673)
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 158910 129 872 ltac:(vm_compute;auto)) Z2
    (PhysicalPc.get _ _ H 261673 3 866 1110 ltac:(vm_compute;auto))) as W.
  change (word st 330809 <> 4 \/ phase st=4).
  rewrite (WalkBare.measured _ _ H 330809 3 131 163 _ ltac:(vm_compute;auto) W).
  destruct (flag st 158910);[left;discriminate|]. unfold phase. lia.
Qed.
End Path.

Lemma phase_live init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 CacheCount.pending (fst(s j))=true -> phase (fst(s j))<>4.
Proof.
 induction j as [|j IH];[lia|]. intros L N R.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (reset _ _ _ _ P) as [d [H Z0]]. destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (WalkLive.load _ _ _ _ _ H Z0 J U) as [A B].
 rewrite (CacheLatch.update _ _ H) in B.
 unfold CacheCount.pending,flag in R. rewrite B in R. rewrite A.
 destruct (powered _) eqn:K;[|discriminate].
 rewrite (branches _ _ H). destruct (flag _ 158767);[discriminate|]. destruct (flag _ 158782);[discriminate|].
 assert (V:phase (fst(s j))<>4).
 { destruct (Stq.on_trace _ _ _ _ P) as [a [T D]].
   destruct (CacheLatch.slot _ _ T D R) as [_ [Y|[_ Y]]].
   - pose proof (proj2 (proj2 (FaFlow.pop _ _ H Y))) as E.
     rewrite (WalkStop.idle _ _ H) in E. apply Z.eqb_eq in E. lia.
   - refine (IH P _ Y). destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ P) in K;discriminate|lia]. }
 destruct (flag _ 158920);[destruct (idle _ _ H)|destruct (busy _ _ H)];tauto.
Qed.
End NpcDeepJalFaCancel.
