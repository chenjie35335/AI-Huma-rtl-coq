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
Module MemReady.
Definition rob_flag st i := bitSlice (word st (Dest.row i)) 26 27.
Definition sel k w o := Tap (id k) w (Some o) (pg k) (ix k).
Definition port u := nth (115+2*u) assert_ports (0,0).
Record header := Header { out:Z; gate:pin; masked:pin; valid:pin; pred:pin }.
Definition header_of (i:nat) := nth i [
  Header 364902 (Pin 335303 329 484) (Pin 200476 325 201) (Pin 174742 322 753) (Pin 174758 278 659);
  Header 364906 (Pin 335301 309 294) (Pin 200510 306 514) (Pin 177057 302 843) (Pin 177060 266 60);
  Header 364914 (Pin 335022 348 264) (Pin 201324 346 173) (Pin 174785 343 161) (Pin 174801 278 662);
  Header 364918 (Pin 335021 309 295) (Pin 201359 306 515) (Pin 177069 302 844) (Pin 177072 266 73);
  Header 364926 (Pin 334868 356 180) (Pin 202173 355 358) (Pin 174826 352 217) (Pin 174841 278 665);
  Header 364930 (Pin 334867 309 296) (Pin 202207 306 516) (Pin 177081 302 845) (Pin 177083 266 86);
  Header 364938 (Pin 334840 359 107) (Pin 203021 358 214) (Pin 174866 357 320) (Pin 174882 278 668);
  Header 364942 (Pin 334839 309 297) (Pin 203055 306 517) (Pin 177092 302 846) (Pin 177094 266 99);
  Header 364950 (Pin 334520 365 139) (Pin 203687 360 538) (Pin 174907 360 106) (Pin 174923 278 671);
  Header 364954 (Pin 334519 309 298) (Pin 203720 306 518) (Pin 177103 302 847) (Pin 177105 266 112);
  Header 364964 (Pin 334403 381 600) (Pin 204606 380 225) (Pin 174944 378 39) (Pin 174959 278 674);
  Header 364968 (Pin 334401 309 299) (Pin 204632 306 519) (Pin 177114 302 848) (Pin 177116 266 125);
  Header 364976 (Pin 334380 386 279) (Pin 205516 384 297) (Pin 174981 383 768) (Pin 174998 278 677);
  Header 364980 (Pin 334379 309 300) (Pin 205542 306 520) (Pin 177125 302 849) (Pin 177128 266 138);
  Header 364988 (Pin 334358 392 876) (Pin 206102 391 506) (Pin 175021 388 385) (Pin 175037 278 680);
  Header 364992 (Pin 334357 309 301) (Pin 206125 306 521) (Pin 177138 302 850) (Pin 177140 266 151)] (Header 364902 (Pin 335303 329 484) (Pin 200476 325 201) (Pin 174742 322 753) (Pin 174758 278 659)).
Definition rob (i:nat) := nth i [
  (Pin 57950 217 42);
  (Pin 57966 217 43);
  (Pin 57983 217 44);
  (Pin 57999 217 45);
  (Pin 58015 217 46);
  (Pin 58031 217 47);
  (Pin 58047 217 48);
  (Pin 58063 217 49)] ((Pin 57950 217 42)).
Definition header_ok u h :=
  port u = (out h,out h+1) /\
  at_pin (valid h) 1 /\
  drives (masked h) 1 (VExprBinOp VBinLAnd (node 2) (ref (valid h))) /\
  drives (gate h) 1 (VExprCond (ref (masked h)) (RV.lit 1 1) (RV.lit 1 0)) /\
  row_at outputs 0 (230+4*u) = Some (eqn (out h) (ref (gate h))) /\
  row_at outputs 0 (231+4*u) = Some (eqn (out h+1) (ref (pred h))).
Lemma certified u : (u<16)%nat -> header_ok u (header_of u).
Proof. do 16 (destruct u;[intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Lemma rob_table i : (i<8)%nat -> at_pin (rob i) 147 /\ id (rob i) = Dest.row i.
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Section Decode.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma header_value u b : (u<16)%nat -> B 2 (rst st) ->
  B (id (pred (header_of u))) b ->
  (DutTrace.guarded st (port u) <->
    (rst st=true -> word st (id (valid (header_of u)))=1 -> b=true)).
Proof.
  intros I R V. destruct (certified u I) as [P [T [A [K [G D]]]]].
  pose proof (Stq.conjunction _ _ H _ _ _ _ _ A R (tap_bit _ _ H _ _ _ T)) as W.
  assert (Y:B (id (gate (header_of u))) (rst st && flag st (id (valid (header_of u))))).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast,ref,node. cbn [evalExpr].
    unfold PhysicalGuard.read in W. rewrite W. destruct (_ && _)%bool;reflexivity. }
  rewrite P. unfold DutTrace.guarded. cbn [fst snd].
  rewrite (ContGate.port_bit _ _ H _ _ _ _ G Y),(ContGate.port_bit _ _ H _ _ _ _ D V).
  unfold flag. rewrite andb_true_iff, Z.eqb_eq. tauto.
Qed.
Lemma both k e f x y : drives k 1 (VExprBinOp VBinLAnd e f) ->
  E e=value 1 (Z.b2z x) -> E f=value 1 (Z.b2z y) -> B (id k) (x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma equal k w e f x y :
  drives k 1 (VExprBinOp VBinEq e f) ->
  good d st w e x -> good d st w f y -> B (id k) (x =? y).
Proof.
  intros T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma slice k w o n : at_pin k w -> 0<n -> 0<=o -> o+n<=w -> w<2^32 ->
  good d st n (tap_expr n (sel k w o)) (bitSlice (word st (id k)) o (o+n)).
Proof.
  intros T A C D W. exact (good_tap _ _ H n (sel k w o) A (conj T (conj C (conj D W)))).
Qed.
Lemma rob_read i : (i<8)%nat ->
  good d st 1 (tap_expr 1 (sel (rob i) 147 26)) (rob_flag st i) /\
  good d st 7 (tap_expr 7 (sel (rob i) 147 27)) (ExLoadRetire.robno st i).
Proof.
  intro I. destruct (rob_table i I) as [T J].
  unfold rob_flag, ExLoadRetire.robno. rewrite <- J.
  split; [exact (slice _ _ 26 1 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))|
          exact (slice _ _ 27 7 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))].
Qed.
End Decode.
End MemReady.
