From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutLdStep HumaDutStqFastTypeQBDReady HumaDutPipelineStoreEligible HumaDutBus HumaDutStore HumaDutLoadCore
 HumaDutGuard HumaDutReadRoute HumaDutCsrIrq HumaDutSqNextWb HumaDutStq HumaDutStqWrite
 HumaDutWbBase HumaDutPack HumaDutNpcDeepLdMask.
Module PipelineStoreMmio.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus Bus NativeStore.
Definition inputs64:=(Cat (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 129035 439 429) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128858 439 431) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128687 439 433) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128526 439 435) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128369 439 309) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128212 439 311) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 128056 439 313) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127900 439 315) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127742 439 317) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127566 439 319) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127391 439 321) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127209 439 323) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 127032 439 325) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 126855 439 327) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 126679 439 329) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 126503 439 331) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 126322 439 333) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 126148 439 335) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125972 439 337) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125791 439 339) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125615 439 341) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125435 439 343) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125249 439 345) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 125070 439 347) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124892 439 349) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124716 439 351) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124535 439 353) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124359 439 355) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124179 439 357) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 124000 439 359) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 123822 439 361) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 123643 439 363) 1))))))) (Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 123466 439 365) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 123286 439 367) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 123107 439 369) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122930 439 371) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122748 439 373) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122574 439 375) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122395 439 377) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122214 439 379) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 122037 439 381) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 121858 439 383) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 121679 439 385) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 121501 439 387) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 121321 439 389) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 121146 439 391) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120964 439 393) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120785 439 395) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120609 439 397) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120429 439 399) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120252 439 401) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 120074 439 403) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 119893 439 405) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 119715 439 407) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 119535 439 409) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 119357 439 411) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 119177 439 413) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118998 439 415) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118822 439 417) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118639 439 419) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118464 439 421) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118286 439 423) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 118104 439 425) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 117928 439 427) 1)))))))).
Fixpoint repeat_gate (n:nat) := match n with
 | O =>Field 1 (Tap 157072 1 None 619 337)
 | S k => Cat (repeat_gate k) (repeat_gate k)
 end.
Definition bits:=repeat_gate 6.
Lemma good:well inputs64 /\ well bits.
Proof. split;[apply (checked [439]%nat)|apply (checked [619]%nat)];vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<64)%nat ->
 seek inputs64 (Z.of_nat i) 1=Some (id (PipelineStoreEligible.eligible i),0).
Proof. intro I. do 64 (destruct i;[reflexivity|]);lia. Qed.
Definition selected:=VExprBinOp VBinShr (expr inputs64) (VExprBinOp VBinMul (node 247224) (RV.num 1)).
Lemma driven: drives (L 157068 441 1035) 1 selected.
Proof. vm_compute;reflexivity. Qed.
Lemma mask:drives (L 232162 620 827) 64 (VExprBinOp VBinBAnd (expr bits) (node 157073)).
Proof. vm_compute;reflexivity. Qed.
Definition head st:=word st 247224.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma eligible q:0<=q<64 -> SqNextWb.committed st q=false ->
 Z.testbit (MatchTree.contents st inputs64) q=false.
Proof.
 intros Q C. set (i:=Z.to_nat q). replace q with (Z.of_nat i) in * by (unfold i;lia).
 assert (I:(i<64)%nat) by lia. pose proof (at_bit i I) as U.
 pose proof (proj1 (forallb_forall _ _) PipelineStoreEligible.cert _ (proj2 (in_seq 64 0 i) ltac:(lia))) as W.
 unfold PipelineStoreEligible.check,StqFastTypeQBDReady.stage in W. cbv zeta in W. rewrite !andb_true_iff in W.
 pose proof (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ (proj2 (proj2 W)))) as A.
 rewrite <-Reclaim.extract by lia.
 rewrite <- (PipelineStoreEligible.blocked _ _ _ H I C).
 exact (f_equal (fun x=>x=?1) (MatchExtract.full _ _ _ (Z.of_nat i) 1 _ H (proj1 good) ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat i+1<=64);lia) U (proj1 (PhysicalPc.get _ _ H _ _ _ _ A)))).
Qed.
Lemma active:flag st 157068=Z.testbit (MatchTree.contents st inputs64) (head st).
Proof.
 destruct (PhysicalPc.get _ _ H 247224 6 856 714 ltac:(vm_compute;auto)) as [A X].
 destruct (evaluate _ _ _ H (proj1 good)) as [B Y].
 set (n:=head st). set (u:=MatchTree.contents st inputs64).
 assert (R:rd d st 157068=value 1 ((Z.shiftr u n) mod 2^1)).
 { apply (compute _ _ H _ _ _ _ _ _ driven).
   unfold ev,RV.resize,RV.cast,selected,node. cbn [evalExpr sfbits].
   unfold rd in X. unfold ev in Y. rewrite X,Y.
   change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ 1 32 false)
        (Build_SZ (Z.shiftr (u mod 2^64) (((n mod 2^6) * 1) mod 2^32)) 64 false))
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   change (0<=n<2^6) in A. change (0<=u<2^64) in B.
   rewrite (Z.mod_small u (2^64) B),(Z.mod_small n (2^6) A),Z.mul_1_r,(Z.mod_small n (2^32) ltac:(lia)).
   change (Sret (HMapBits (szBAnd (Build_SZ ((Z.shiftr u n) mod 2^1) 1 false)
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
 change ((((Z.shiftr u n) mod 2)=?1)=Z.testbit u n).
 assert (E:0<=n) by exact (proj1 A).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l by lia. destruct (Z.testbit u n);reflexivity.
Qed.
Lemma off : SqNextWb.committed st (head st)=false -> word st 157072=0.
Proof.
 intro C.
 pose proof (proj1 (PhysicalPc.get _ _ H 247224 6 856 714 ltac:(vm_compute;auto))) as R.
 pose proof (eq_trans active (eligible _ R C)) as E.
 pose proof (tap_bit _ _ H 157068 441 1035 ltac:(vm_compute;auto)) as T. rewrite E in T.
 destruct (good_tap _ _ H 1 (Tap 157078 166 (Some 161) 104 997)
   ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [X Y].
 destruct (ReadZero.bool1 _ X) as [b B]. rewrite B in Y.
 pose proof (ReadZero.logical _ _ H (L 157069 445 879) (node 157068)
   (tap_expr 1 (Tap 157078 166 (Some 161) 104 997)) false b ltac:(vm_compute;reflexivity) T Y) as D.
 pose proof (CsrIrq.land _ _ H 157072 619 337 157069 157071 false _
   ltac:(vm_compute;reflexivity) D (tap_bit _ _ H 157071 618 8 ltac:(vm_compute;auto))) as U.
 exact (LdStep.zero _ _ H 157072 619 337 ltac:(vm_compute;auto) (ReadRoute.bit_value _ _ _ _ U)).
Qed.
Lemma absent q : 0<=q<64 -> SqNextWb.committed st q=false ->
 StqWrite.grab st (Stq.Pin 232162 620 827) q 1=0.
Proof.
 intros Q C.
 pose proof (same _ _ _ _ _ (wiring d st H _ _ _ _ _ _ mask ltac:(lia)
   (clear_bits d st 64 ltac:(lia) (expr bits) (node 157073) _ _ (evaluate d st _ H (proj2 good))
    (PhysicalPc.get d st H 157073 64 12 1255 ltac:(vm_compute;auto))))) as T.
 pose proof (NpcDeepLdMask.shifted _ _ H (L 157073 12 1255) (L 247224 856 714)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as A.
 change (word st 157073=Z.shiftl 1 (head st)) in A.
 change (bitSlice (word st 232162) q (q+1)=0).
 cbn [ReadZero.id] in T. rewrite T,A.
 assert (B:Z.testbit (Z.land (MatchTree.contents st bits) (Z.shiftl 1 (head st))) q=false).
 { rewrite Z.land_spec. destruct (Z.eq_dec q (head st)) as [Eq|D].
   - rewrite Eq in C.
     assert (Zero:forall n,MatchTree.contents st (repeat_gate n)=0).
     { induction n as [|n IH];[exact (off C)|]. cbn [repeat_gate MatchTree.contents]. rewrite IH.
       unfold parts. rewrite !Zmod_0_l,Z.shiftl_0_l. reflexivity. }
     unfold bits. rewrite Zero,Z.bits_0. reflexivity.
   - rewrite Z.shiftl_spec by lia. rewrite andb_false_iff. right.
     destruct (q-head st) eqn:E;[lia|destruct p;reflexivity|reflexivity]. }
 rewrite <- Reclaim.extract in B by lia. apply Z.eqb_neq in B.
 pose proof (bitSlice_bounds q (q+1) (Z.land (MatchTree.contents st bits) (Z.shiftl 1 (head st)))) as U.
 replace (Z.max 0 (q+1-q)) with 1 in U by lia. lia.
Qed.
End Circuit.
Theorem clear d st q: observed d st -> 0<=q<64 -> SqNextWb.committed st q=false ->
 StqWrite.grab st (Stq.Pin 232162 620 827) q 1=0.
Proof. intro H. exact (absent _ _ H q). Qed.
End PipelineStoreMmio.
