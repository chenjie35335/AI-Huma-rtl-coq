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
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyQueue HumaDutSqCursor.
Import MemReadyStore.
Module MemReadyRing.
Definition count st := word st 247222.
Definition low := Tap 247222 7 (Some 0) 856 712.
Definition amount := tap_expr 6 low.
Definition all := RV.lit 64 (2^64-1).
Definition shifted := VExprBinOp VBinShl all
  (VExprCond (VExprBinOp VBinLt amount (RV.num 64)) amount (RV.num 64)).
Definition sh n := Z.shiftl (2^64-1) n mod 2^64.
Lemma inverse n : 0<=n<64 -> 2^64-1-sh n = Z.ones n.
Proof.
  intro N.
  assert (T:forallb (fun i => (2^64-1-sh (Z.of_nat i)) =? Z.ones (Z.of_nat i)) (seq 0 64) = true)
    by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) T (Z.to_nat n)
    (proj2 (in_seq 64 0 (Z.to_nat n)) ltac:(lia))) as E.
  cbv beta in E. rewrite Z2Nat.id in E by lia. now apply Z.eqb_eq.
Qed.
Definition thermometer n := if n >=? 64 then 2^64-1 else Z.ones (n mod 64).
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation R := (rd d st).
Lemma size : 0<=count st<128.
Proof. exact (proj1 (PhysicalPc.get _ _ H 247222 7 856 712 ltac:(vm_compute;auto))). Qed.
Lemma full : R 117587=value 1 (Z.b2z (count st >=? 64)).
Proof.
  apply (compute _ _ H 117587 1 13 118 (VExprBinOp VBinGe (node 247222) (RV.lit 7 64)) _
     ltac:(vm_compute;reflexivity)).
  destruct (PhysicalPc.get _ _ H 247222 7 856 712 ltac:(vm_compute;auto)) as [B E].
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z ((count st mod 2^7) >=? 64) mod 2) mod 2) 1)=value 1 (Z.b2z (count st >=? 64))).
  fold (count st) in B. rewrite (Z.mod_small _ _ B). destruct (count st >=?64);reflexivity.
Qed.
Lemma shift_value : R 117588=value 64 (sh (count st mod 64)).
Proof.
  apply (compute _ _ H 117588 64 13 119 shifted _ ltac:(vm_compute;reflexivity)).
  destruct (good_tap _ _ H 6 low ltac:(lia) ltac:(split;[vm_compute;auto|cbn;lia])) as [B E].
  assert (X:pick st 6 low=count st mod 64).
  { change (bitSlice (count st) 0 6 = count st mod 64).
    rewrite bitSlice_alt by lia. unfold bitSlice'. now rewrite Z.div_1_r. }
  unfold ev,RV.resize,RV.cast,shifted,amount. cbn [evalExpr]. unfold ev in E. rewrite E,X.
  rewrite X in B. set (n:=count st mod 64) in *.
  change (Sret (HMapBits (szBAnd (szCastV (Build_SZ 64 32 false) (szBShl (Build_SZ (2^64-1) 64 false)
    (hbits (if szIsZero (Build_SZ (Z.b2z ((n mod 2^6) <? 64)) 1 false) then HMapBits (Build_SZ 64 32 false) else HMapBits (Build_SZ n 6 false))))) (Build_SZ (2^64-1) 64 false))) = value 64 (sh n)).
  rewrite (Z.mod_small _ _ B),(proj2 (Z.ltb_lt n 64) ltac:(lia)).
  change (value 64 (Z.land ((Z.shiftl (2^64-1) (n mod 2^6) mod 2^64) mod 2^64) (Z.ones 64)) = value 64 (sh n)).
  rewrite (Z.mod_small _ _ B),Z.land_ones,!Zmod_mod by lia. reflexivity.
Qed.
Lemma thermo_value : R 117590=value 64 (thermometer (count st)).
Proof.
  assert (X:R 117589=value 64 (2^64-1-sh (count st mod 64))).
  { apply (compute _ _ H 117589 64 56 67 (VExprUniOp VUniNeg (RV.resize 64 (node 117588))) _
      ltac:(vm_compute;reflexivity)).
    assert (B:0<=sh (count st mod 64)<2^64) by (unfold sh;apply Z.mod_pos_bound;lia).
    apply resize_same;[lia|lia|]. unfold ev. cbn [evalExpr]. fold (ev d st).
    rewrite (resize_same d st 64 (node 117588) _ ltac:(lia) B shift_value). reflexivity. }
  assert (Y:good d st 64 all (2^64-1)) by (split;[lia|reflexivity]).
  assert (Z0:good d st 64 (node 117589) (2^64-1-sh (count st mod 64))).
  { split;[|exact X]. unfold sh. pose proof (Z.mod_pos_bound (Z.shiftl (2^64-1) (count st mod 64)) (2^64) ltac:(lia)). lia. }
  pose proof (LoadLogic.mux _ _ H 117590 95 532 64 117587 all (node 117589) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) full Y Z0) as T.
  rewrite inverse in T by (apply Z.mod_pos_bound;lia). exact (proj2 T).
Qed.
Definition rot h := (-h) mod 2^6.
Lemma rotation : R 117620=value 6 (rot (SqCursor.head st)).
Proof.
  apply (compute _ _ H 117620 6 12 1253 (VExprUniOp VUniMinus (node 247224)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
  pose proof (proj2 (PhysicalPc.get _ _ H 247224 6 856 714 ltac:(vm_compute;auto))) as E.
  unfold rd in E. rewrite E.
  change (value 6 (Z.land (((-SqCursor.head st) mod 2^6) mod 2^6) (Z.ones 6)) = value 6 (rot (SqCursor.head st))).
  rewrite Z.land_ones,!Zmod_mod by lia. reflexivity.
Qed.
Definition image st := LoadLogic.parts (thermometer (count st)) (thermometer (count st)) 64 64.
Lemma bitmap : R 117591=value 128
  (Z.shiftr (image st mod 2^128) (rot (SqCursor.head st)) mod 2^128).
Proof.
  apply (compute _ _ H 117591 128 105 66 (VExprBinOp VBinShr
    (join 128 64 (node 117590) (node 117590)) (node 117620)) _ ltac:(vm_compute;reflexivity)).
  pose proof (LoadLogic.join_value d st 64 64 (node 117590) (node 117590) _ _
    ltac:(lia) ltac:(lia) thermo_value thermo_value) as A.
  pose proof rotation as Y.
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
  change (ev d st (join 128 64 (node 117590) (node 117590))=value 128 (image st)) in A.
  rewrite A. unfold ev,node. cbn [evalExpr]. unfold rd in Y. rewrite Y.
  set (r:=rot (SqCursor.head st)).
  change (value 128 (Z.land ((Z.shiftr (image st mod 2^128) (r mod 2^6) mod 2^128) mod 2^128) (Z.ones 128))
    = value 128 (Z.shiftr (image st mod 2^128) r mod 2^128)).
  rewrite Z.land_ones,!Zmod_mod by lia. unfold r,rot. rewrite Zmod_mod. reflexivity.
Qed.
Lemma thermo_bit n : 0<=n<64 ->
  Z.testbit (thermometer (count st)) n = (n <? count st).
Proof.
  intro N. unfold thermometer. destruct (count st >=? 64) eqn:T.
  - apply Z.geb_le in T. rewrite (proj2 (Z.ltb_lt n (count st)) ltac:(lia)).
    change (Z.testbit (Z.ones 64) n=true). now apply Z.ones_spec_low.
  - assert (count st<64) by (apply Z.nle_gt;intro K;apply Z.geb_le in K;congruence). pose proof size as B.
    rewrite (Z.mod_small (count st) 64 ltac:(lia)).
    destruct (n <? count st) eqn:X.
    + apply Z.ltb_lt in X. now apply Z.ones_spec_low.
    + apply Z.ltb_ge in X. now apply Z.ones_spec_high.
Qed.
Lemma rotated_bit n : 0<=n<128 ->
  Z.testbit (image st) n = ((n mod 64) <? count st).
Proof.
  intro N. unfold image,LoadLogic.parts. rewrite Z.lor_spec.
  destruct (Z_lt_ge_dec n 64).
  - rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low,orb_false_l,(Z.mod_small n 64) by lia.
    apply thermo_bit. lia.
  - rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ 64 n),Z.mod_pow2_bits_low,orb_false_r by lia.
    replace (n mod 64) with (n-64) by (apply Z.mod_unique with 1;lia).
    apply thermo_bit. lia.
Qed.
Theorem membership q : 0<=q<64 ->
  live st q = ((q-SqCursor.head st) mod 64 <? count st).
Proof.
  intro Q. unfold live.
  rewrite <- (Z.add_0_l q) at 1.
  replace (Z.shiftr (pick st 64 vec mod 2^64) (0+q) mod 2^1)
   with (bitSlice (pick st 64 vec mod 2^64) q (q+1)).
  2:{ rewrite bitSlice_alt by lia. unfold bitSlice'. replace (q+1-q) with 1 by lia.
      rewrite Z.shiftr_div_pow2,Z.add_0_l by lia. reflexivity. }
  rewrite Reclaim.extract,Z.mod_pow2_bits_low by lia.
  assert (V:pick st 64 vec=bitSlice (word st 117591) 0 64) by reflexivity.
  rewrite V. unfold bitSlice. rewrite Z.land_spec,Z.shiftr_spec by lia.
  change (Z.testbit (word st 117591) (q+0) && Z.testbit (Z.ones 64) q = ((q-SqCursor.head st) mod 64 <? count st)).
  rewrite Z.ones_spec_low,andb_true_r,Z.add_0_r by lia.
  pose proof bitmap as P. rewrite (proj1 (typed _ _ H 105 66 117591 128 ltac:(vm_compute;auto))) in P.
  unfold word at 1. rewrite P.
  set (r:=rot (SqCursor.head st)).
  assert (C:0<=r<64) by (unfold r,rot;apply Z.mod_pos_bound;lia).
  change (Z.testbit (Z.shiftr (image st mod 2^128) r mod 2^128) q = ((q-SqCursor.head st) mod 64 <? count st)).
  rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low,rotated_bit by lia.
  unfold r,rot. change ((q+(-SqCursor.head st mod 64)) mod 64 <? count st =
    ((q-SqCursor.head st) mod 64 <? count st)).
  now rewrite Z.add_mod_idemp_r by lia.
Qed.
End Logic.
Definition ready st i :=
  let q:=SqCursor.position st i in
  (q-SqCursor.head st) mod 64<count st /\
  StqTrace.ff st q 21 1=1 /\ StqTrace.ff st q 11 1=1 /\ StqTrace.ff st q 3 1=1 /\
  StqTrace.ff st q 13 1=0 /\ StqTrace.ff st q 1 1=0 /\ StqTrace.ff st q 5 1=0 /\
  StqTrace.ff st q 15 7=ExLoadRetire.robno st i /\ StqTrace.ff st q 14 1=rob_flag st i.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  DutTrace.guarded st (MemReady.port (pos i)) <->
  (rst st=true -> StqProtocol.committing st i=true -> StqProtocol.permitted st i=true -> ready st i).
Proof.
  intros L I st. pose proof (MemReadyQueue.on_trace _ _ _ _ _ L I) as S. fold st in S. rewrite S.
  assert (K:StqProtocol.committing st i=true -> StqProtocol.permitted st i=true ->
      (MemReadyQueue.ready st i <-> ready st i)).
  { intros A B.
    destruct (StqTrace.on_trace _ _ _ _ _ L I) as [Q [E _]].
    pose proof (StqProtocol.decoded _ _ _ _ _ L I) as F. fold st in Q,E,F.
    rewrite F,A,B in E.
    destruct (proj1 (SqPrefix.enabled _ _ _ _ _ L I) E) as [_ [_ [P _]]].
    fold st in P. destruct (Frame.at_edge _ _ _ _ L) as [d H].
    unfold MemReadyQueue.ready,ready. rewrite (membership d st H _ Q),Z.ltb_lt,P. reflexivity. }
  split;intros X R A B;[apply (proj1 (K A B))|apply (proj2 (K A B))];exact (X R A B).
Qed.
End MemReadyRing.
