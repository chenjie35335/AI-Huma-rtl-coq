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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutRobDoneBase HumaDutRobDoneProgress HumaDutRobDoneCursor HumaDutArbKill HumaDutReadZero HumaDutExLoadResponse HumaDutPc.
Module PipelineLoadHeldMmScan.
Import ReadZero.
Section Circuit.
Variables (d st:State).
Hypothesis H:observed d st.
Definition complete n:=forall l,(l<n)%nat -> Z.of_nat l<Done.count st -> Done.pending st l=0.
Definition status n (b:bool) x:= if b then exists i,(i<n)%nat /\ x=RobProgress.address st (Z.of_nat i) /\ complete i
 else complete n.
Definition scan n e f b x:=good d st 1 e (Z.b2z b) /\ good d st 7 f x /\ status n b x.
Lemma advance n e f b x k u v a:
 (n<8)%nat -> scan n e f b x ->
 PhysicalGuard.read d st k (negb b && Z.gtb (Done.count st) (Z.of_nat n) && negb (Done.pending st n=?0)) ->
 drives a 7 (VExprBinOp VBinAdd (node 260315) (RV.lit 7 (Z.of_nat n))) ->
 drives u 1 (VExprCond (node k) (RV.lit 1 1) e) ->
 drives v 7 (VExprCond (node k) (op a) f) ->
 exists b' x', scan (S n) (op u) (op v) b' x'.
Proof.
 intros N [B [V T]] K A D E.
 set (r:=negb b && Z.gtb (Done.count st) (Z.of_nat n) && negb (Done.pending st n=?0)) in *.
 assert (Good:good d st 7 (op a) (RobProgress.address st (Z.of_nat n))).
 { split;[apply Z.mod_pos_bound;lia|].
   apply (compute _ _ H _ _ _ _ _ _ A).
   destruct (good_tap d st H 7 (Tap 260315 7 None 865 1256) ltac:(lia) ltac:(vm_compute;auto)) as [X G].
   change (ev d st (node 260315)=value 7 (RobCursor.head st)) in G.
   change (0<=RobCursor.head st<2^7) in X.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G. rewrite G.
   change (value 7 (Z.land (((RobCursor.head st mod 2^7 + Z.of_nat n mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))
          = value 7 ((RobCursor.head st+Z.of_nat n) mod 2^7)).
   rewrite Z.land_ones, !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small (Z.of_nat n) (2^7)) by lia. reflexivity. }
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 1 _ D ltac:(lia) K ltac:(split;[lia|reflexivity]) B) as Y.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ E ltac:(lia) K Good V) as Z0.
 exists (r||b),(if r then RobProgress.address st (Z.of_nat n) else x).
 split;[destruct r;exact Y|split;[exact Z0|]].
 unfold status in *. unfold r. destruct b;cbn [negb andb orb].
 - destruct T as (i&I&W). exists i. split;[lia|exact W].
 - destruct (Z.gtb (Done.count st) (Z.of_nat n)) eqn:Win.
   + destruct (Z.eqb_spec (Done.pending st n) 0) as [Eq|D0].
     * intros l L X. destruct (Nat.eq_dec l n) as [->|];[exact Eq|apply T;auto;lia].
     * exists n. split;[lia|auto].
   + intros l L X. apply T;[|exact X]. assert (n<>l) by (intro;subst;pose proof (proj2 (Z.gtb_lt _ _) X);congruence). lia.
Qed.
Lemma readbit k b:good d st 1 (node k) (Z.b2z b) -> PhysicalGuard.read d st k b.
Proof. intros [_ X]. exact X. Qed.
Lemma result:exists b x, scan 8 (node 322242) (node 322243) b x.
Proof.
 assert (V0:scan 0 (RV.lit 1 0) (RV.lit 7 0) false 0).
 { split;[split;[change (0<=0<2);lia|reflexivity]|split;[split;[lia|reflexivity]|intros l I;lia]]. }
 pose proof (Done.in_window d st H 58190 978 0%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W0.
 pose proof (Done.pending_test d st H 58191 218 274 0%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P0.
 pose proof (ArbKill.invert d st H 58621 222 258 _ _ ltac:(vm_compute;reflexivity) P0) as F0.
 pose proof (CsrIrq.land d st H 58622 247 148 _ _ _ _ ltac:(vm_compute;reflexivity) W0 F0) as C0.
 destruct (advance 0%nat _ _ _ _ 58622 (L 322256 250 225) (L 322257 250 226) (L 58623 10 1068) ltac:(lia) V0 C0
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b1 [x1 V1]].
 pose proof (Done.in_window d st H 58221 979 1%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W1.
 pose proof (Done.pending_test d st H 58222 218 687 1%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P1.
 pose proof (ArbKill.invert d st H 58626 225 9 _ _ ltac:(vm_compute;reflexivity) P1) as F1.
 pose proof (ArbKill.invert d st H 58624 251 75 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V1))) as N1.
 pose proof (CsrIrq.land d st H 58625 266 38 _ _ _ _ ltac:(vm_compute;reflexivity) N1 W1) as G1.
 pose proof (CsrIrq.land d st H 58627 267 622 _ _ _ _ ltac:(vm_compute;reflexivity) G1 F1) as C1.
 destruct (advance 1%nat _ _ _ _ 58627 (L 322254 268 52) (L 322255 268 53) (L 58628 10 1069) ltac:(lia) V1 C1
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b2 [x2 V2]].
 pose proof (Done.in_window d st H 58254 980 2%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W2.
 pose proof (Done.pending_test d st H 58255 219 71 2%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P2.
 pose proof (ArbKill.invert d st H 58631 228 9 _ _ ltac:(vm_compute;reflexivity) P2) as F2.
 pose proof (ArbKill.invert d st H 58629 268 457 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V2))) as N2.
 pose proof (CsrIrq.land d st H 58630 269 579 _ _ _ _ ltac:(vm_compute;reflexivity) N2 W2) as G2.
 pose proof (CsrIrq.land d st H 58632 270 419 _ _ _ _ ltac:(vm_compute;reflexivity) G2 F2) as C2.
 destruct (advance 2%nat _ _ _ _ 58632 (L 322252 277 89) (L 322253 277 90) (L 58633 10 1070) ltac:(lia) V2 C2
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b3 [x3 V3]].
 pose proof (Done.in_window d st H 58285 981 3%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W3.
 pose proof (Done.pending_test d st H 58287 219 476 3%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P3.
 pose proof (ArbKill.invert d st H 58637 231 9 _ _ ltac:(vm_compute;reflexivity) P3) as F3.
 pose proof (ArbKill.invert d st H 58634 278 654 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V3))) as N3.
 pose proof (CsrIrq.land d st H 58636 279 521 _ _ _ _ ltac:(vm_compute;reflexivity) N3 W3) as G3.
 pose proof (CsrIrq.land d st H 58638 286 40 _ _ _ _ ltac:(vm_compute;reflexivity) G3 F3) as C3.
 destruct (advance 3%nat _ _ _ _ 58638 (L 322250 287 108) (L 322251 287 109) (L 58639 10 1071) ltac:(lia) V3 C3
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b4 [x4 V4]].
 pose proof (Done.in_window d st H 58317 982 4%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W4.
 pose proof (Done.pending_test d st H 58318 219 883 4%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P4.
 pose proof (ArbKill.invert d st H 58642 234 9 _ _ ltac:(vm_compute;reflexivity) P4) as F4.
 pose proof (ArbKill.invert d st H 58640 288 64 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V4))) as N4.
 pose proof (CsrIrq.land d st H 58641 295 27 _ _ _ _ ltac:(vm_compute;reflexivity) N4 W4) as G4.
 pose proof (CsrIrq.land d st H 58643 296 83 _ _ _ _ ltac:(vm_compute;reflexivity) G4 F4) as C4.
 destruct (advance 4%nat _ _ _ _ 58643 (L 322248 296 924) (L 322249 296 925) (L 58644 10 1072) ltac:(lia) V4 C4
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b5 [x5 V5]].
 pose proof (Done.in_window d st H 58349 983 5%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W5.
 pose proof (Done.pending_test d st H 58350 220 306 5%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P5.
 pose proof (ArbKill.invert d st H 58647 237 9 _ _ ltac:(vm_compute;reflexivity) P5) as F5.
 pose proof (ArbKill.invert d st H 58645 301 155 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V5))) as N5.
 pose proof (CsrIrq.land d st H 58646 304 336 _ _ _ _ ltac:(vm_compute;reflexivity) N5 W5) as G5.
 pose proof (CsrIrq.land d st H 58648 307 226 _ _ _ _ ltac:(vm_compute;reflexivity) G5 F5) as C5.
 destruct (advance 5%nat _ _ _ _ 58648 (L 322246 312 150) (L 322247 312 151) (L 58649 10 1073) ltac:(lia) V5 C5
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b6 [x6 V6]].
 pose proof (Done.in_window d st H 58380 984 6%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W6.
 pose proof (Done.pending_test d st H 58381 220 717 6%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P6.
 pose proof (ArbKill.invert d st H 58652 240 9 _ _ ltac:(vm_compute;reflexivity) P6) as F6.
 pose proof (ArbKill.invert d st H 58650 320 74 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V6))) as N6.
 pose proof (CsrIrq.land d st H 58651 324 63 _ _ _ _ ltac:(vm_compute;reflexivity) N6 W6) as G6.
 pose proof (CsrIrq.land d st H 58653 328 110 _ _ _ _ ltac:(vm_compute;reflexivity) G6 F6) as C6.
 destruct (advance 6%nat _ _ _ _ 58653 (L 322244 333 60) (L 322245 333 61) (L 58654 10 1074) ltac:(lia) V6 C6
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b7 [x7 V7]].
 pose proof (Done.in_window d st H 58412 985 7%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as W7.
 pose proof (Done.pending_test d st H 58413 221 154 7%nat ltac:(lia) ltac:(vm_compute;reflexivity)) as P7.
 pose proof (ArbKill.invert d st H 58658 243 9 _ _ ltac:(vm_compute;reflexivity) P7) as F7.
 pose proof (ArbKill.invert d st H 58656 338 181 _ _ ltac:(vm_compute;reflexivity) (readbit _ _ (proj1 V7))) as N7.
 pose proof (CsrIrq.land d st H 58657 342 299 _ _ _ _ ltac:(vm_compute;reflexivity) N7 W7) as G7.
 pose proof (CsrIrq.land d st H 58659 345 240 _ _ _ _ ltac:(vm_compute;reflexivity) G7 F7) as C7.
 destruct (advance 7%nat _ _ _ _ 58659 (L 322242 348 142) (L 322243 348 143) (L 58660 10 1075) ltac:(lia) V7 C7
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as [b8 [x8 V8]].
 exact (ex_intro _ b8 (ex_intro _ x8 V8)).
Qed.
End Circuit.
End PipelineLoadHeldMmScan.
