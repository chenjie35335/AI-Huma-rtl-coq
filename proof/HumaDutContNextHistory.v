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
From Huma Require Import HumaDutWbBase.
Module ContHistory.
Record muxes := Stages {mid:Z; fill:Z; p:nat; n:nat; q:nat; r:nat; t:nat}.
Definition cert i w e prev next a :=
  row_at cells (p a) (n a) = Some (assignment (mid a) w
    (VExprCond (tap_expr 1 (lane i)) e (node prev))) /\
  row_at cells (q a) (r a) = Some (assignment next w
    (VExprCond (node 2) (node (mid a)) (node (fill a)))) /\
  input_at (fill a) 14 (t a).
Definition pc_key i := nth i [232939;359879;359874;359870;359866;359861;359857;359853;359848] 0.
Definition pc_path i := nth i [
  Stages 359877 394956 386 195 388 245 783;
  Stages 359873 394954 391 371 392 803 781;
  Stages 359869 394952 395 561 403 218 779;
  Stages 359865 394950 406 502 411 541 777;
  Stages 359860 394948 415 707 417 41 775;
  Stages 359856 394946 418 657 420 519 773;
  Stages 359852 394944 427 556 431 222 771;
  Stages 359847 394942 433 454 436 762 769] (Stages 0 0 0 0 0 0 0).
Definition seen_key i := nth i [235474;359881;359876;359872;359868;359863;359859;359855;359851] 0.
Definition seen_path i := nth i [
  Stages 359880 394957 302 835 306 506 784;
  Stages 359875 394955 309 293 316 56 782;
  Stages 359871 394953 322 754 325 202 780;
  Stages 359867 394951 329 485 334 230 778;
  Stages 359862 394949 339 326 343 162 776;
  Stages 359858 394947 346 174 348 265 774;
  Stages 359854 394945 352 218 355 359 772;
  Stages 359849 394943 356 181 357 321 770] (Stages 0 0 0 0 0 0 0).
Lemma table i : (i<8)%nat ->
  cert i 32 (node (key (Npc.npc i))) (pc_key i) (pc_key (S i)) (pc_path i) /\
  cert i 1 (RV.lit 1 1) (seen_key i) (seen_key (S i)) (seen_path i).
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Fixpoint replay st i (old : Z * Z) :=
  match i with
  | O => old
  | S k => if active st k then (1, Npc.result st k) else replay st k old
  end.
Definition stored st := (word st 235474,word st 232939).
Section Comb.
Variables d st:State.
Hypotheses (H:observed d st) (R:PhysicalGuard.read d st 2 (rst st)) (F:routed d st).
Local Notation G := (Select.good d st).
Lemma stage i w e prev next a x y : (i<8)%nat -> 0<w -> rst st=true ->
  cert i w e prev next a -> G w e y -> G w (node prev) x ->
  G w (node next) (if active st i then y else x).
Proof.
  intros I W T [A [B C]] [Y U] [X V].
  assert (D:0 <= (if active st i then y else x) < 2^w) by (destruct (active st i);assumption).
  assert (K:rd d st (mid a) = value w (if active st i then y else x)).
  { apply (compute _ _ H _ _ _ _ _ _ A). apply resize_same;[exact W|exact D|].
    unfold ev. cbn [evalExpr]. fold (ev d st).
    rewrite (slot d st H i I),U,V,(live d st H R),T. destruct (active st i); reflexivity. }
  split;[exact D|]. rewrite T in R.
  exact (Select.mux_value d st H _ _ _ _ _ _ _ _ B W D R K (F _ _ _ C)).
Qed.
Lemma replay_value (N : forall i, (i<8)%nat -> successor st i = Npc.result st i) :
  rst st=true -> forall i, (i<=8)%nat ->
  G 1 (node (seen_key i)) (fst (replay st i (stored st))) /\
  G 32 (node (pc_key i)) (snd (replay st i (stored st))).
Proof.
  intros T i. induction i as [|i IH]; intro I.
  - split.
    + exact (PhysicalPc.get _ _ H 235474 1 848 833 ltac:(vm_compute;auto)).
    + exact (PhysicalPc.get _ _ H 232939 32 846 973 ltac:(vm_compute;auto)).
  - destruct (IH ltac:(lia)) as [A B].
    assert (J:(i<8)%nat) by lia. destruct (table i J) as [P S].
    assert (U:G 1 (RV.lit 1 1) 1) by (split;[cbn;lia|reflexivity]).
    assert (V:G 32 (node (key (Npc.npc i))) (Npc.result st i)).
    { rewrite <- (N i J). unfold successor. rewrite (proj2 (NpcCert.table st i J)).
      destruct (NpcCert.certified i J) as [_ [_ [_ [C _]]]].
      exact (PhysicalPc.get _ _ H _ _ _ _ C). }
    pose proof (stage i 1 _ _ _ _ _ _ J ltac:(lia) T S U A) as W.
    pose proof (stage i 32 _ _ _ _ _ _ J ltac:(lia) T P V B) as X.
    cbn [replay]. destruct (active st i); exact (conj W X).
Qed.
Definition advance := if rst st then replay st 8 (stored st) else (0,0).
Lemma values (N : forall i, (i<8)%nat -> successor st i = Npc.result st i) :
  G 1 (node 359883) (fst advance) /\ G 32 (node 359882) (snd advance).
Proof using Type H R F.
  assert (A:G 1 (RV.lit 1 0) 0) by (split;[cbn;lia|reflexivity]).
  assert (B:G 32 (RV.lit 32 0) 0) by (split;[cbn;lia|reflexivity]).
  pose proof (replay_value N) as PV.
  assert (Y:exists x, G 1 (node 359851) (fst x) /\ G 32 (node 359848) (snd x) /\
      (rst st=true -> x=replay st 8 (stored st))).
  { destruct (rst st) eqn:T.
    - exists (replay st 8 (stored st)). destruct (PV eq_refl 8%nat ltac:(lia)) as [U V].
      exact (conj U (conj V (fun _ => eq_refl))).
    - exists (word st 359851, word st 359848).
      split;[exact (PhysicalPc.get _ _ H 359851 1 357 321 ltac:(vm_compute;auto))|].
      split;[exact (PhysicalPc.get _ _ H 359848 32 436 762 ltac:(vm_compute;auto))|discriminate]. }
  destruct Y as [x [U [V E]]].
  pose proof (LoadLogic.mux _ _ H 359883 358 215 1 2 (node 359851) (RV.lit 1 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) R U A) as Z1.
  pose proof (LoadLogic.mux _ _ H 359882 440 480 32 2 (node 359848) (RV.lit 32 0) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) R V B) as Z2.
  unfold advance. destruct (rst st); [rewrite (E eq_refl) in Z1,Z2|]; exact (conj Z1 Z2).
Qed.
End Comb.
Lemma transition start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  stored (fst (snapshots (S j))) = advance (fst (snapshots j)).
Proof.
  intro L. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (DutEdge.at_edge _ _ _ _ L) as [m [M U]].
  pose proof (EdgeRetire.capture _ _ _ 232939 32 359882 846 973 440 480 M U
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as PC.
  pose proof (EdgeRetire.capture _ _ _ 235474 1 359883 848 833 358 215 M U
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as SE.
  destruct (DutInput.at_edge _ _ _ _ P) as [d [H [I D]]].
  set (st:=fst (snapshots j)) in *.
  assert (F : routed d st).
  { intros f p n V. unfold input_at in V.
    destruct (row_at inputs p n) as [[a w b o e]|] eqn:E; [|contradiction].
    destruct o; [contradiction|]. change (a=f) in V. subst f.
    destruct (D _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (I _ _ _ E) X). }
  assert (R : PhysicalGuard.read d st 2 (rst st)).
  { destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
    change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
    assert (Y : exists b, z=Z.b2z b).
    { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
    destruct Y as [b ->].
    assert (T : PhysicalGuard.read d st 2 b) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
    unfold rst. now rewrite (ReadRoute.bit_value _ _ _ _ T). }
  destruct (values d st H R F (fun i J => NpcTrace.on_trace _ _ _ _ i P J))
    as [[_ V] [_ W]].
  pose proof (WbBase.observed_pin d st 359883 1 (fst (advance st)) V) as A.
  pose proof (WbBase.observed_pin d st 359882 32 (snd (advance st)) W) as B.
  unfold stored at 1. unfold word. rewrite PC,SE,A,B.
  change ((fst (advance st),snd (advance st)) = advance st). destruct (advance st); reflexivity.
Qed.
Fixpoint history (snapshots:nat -> IFF) j : Z * Z :=
  match j with
  | O => (0,0)
  | S k => let st:=fst (snapshots k) in
    if rst st then replay st 8 (history snapshots k) else (0,0)
  end.
Lemma reset_initial start env snapshots :
  DutTrace.legal start env snapshots O -> rst (fst (snapshots O)) = false.
Proof.
  intro L. destruct (ContGate.context _ _ _ _ L) as [d [_ [_ R]]].
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z0 & _).
  pose proof (Retire.unique _ _ _ _ _ R Z0) as E.
  destruct (rst (fst (snapshots O)));[discriminate|reflexivity].
Qed.
Lemma accumulated start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  stored (fst (snapshots (S j))) = history snapshots (S j).
Proof.
  induction j as [|j IH];intro L;rewrite (transition _ _ _ _ L);unfold advance.
  - cbn [history]. now rewrite (reset_initial _ _ _ (DutEdge.previous _ _ _ _ L)).
  - rewrite (IH (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st:=fst (snapshots j) in
  diagnostic st 71 <->
  (rst st=true -> active st O=true -> fst (history snapshots j)=1 ->
   cur st O=snd (history snapshots j)).
Proof.
  intros L st. destruct (ContGate.context _ _ _ _ L) as [d [H [R _]]].
  unfold st. rewrite (ContGate.head _ _ H R).
  destruct j as [|j].
  - rewrite (reset_initial _ _ _ L). split;intros _ E;discriminate.
  - rewrite <- (accumulated _ _ _ _ L). unfold seen,flag,expected,stored. cbn [fst snd].
    now rewrite Z.eqb_eq.
Qed.
End ContHistory.
