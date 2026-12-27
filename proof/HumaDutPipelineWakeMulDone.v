From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStatusBits HumaDutExMulReady.
From Huma Require Import HumaDutExMulComplete HumaDutPipelineWakeClear HumaDutNpcDeepLdIqDeny HumaDutCsrIrq.
Module PipelineWakeMulDone.
Import StatusBits ExMulReady ExMulComplete.
Definition bank (b:bool):=if b then ExMulComplete.p2 else ExMulComplete.p0.
Definition deps (b:bool):=if b then L 236947 849 975 else L 236934 849 962.
Definition hit (b:bool):=if b then L 56724 295 68 else L 56640 295 66.
Definition anybits (b:bool):=if b then L 56725 296 117 else L 56641 296 115.
Definition clear st b:=flag st 53563=true -> flag st (id (conflict (bank b)))=false.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Lemma protect b : flag st 89879=false ->
 (flag st 236994=true -> Z.land (word st (id (deps b))) (word st 165934)=0) ->
 clear st b.
Proof.
 intros F K G. destruct (PipelineWakeClear.single _ _ b H F) as [O J].
 pose proof (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),F,orb_false_l in G.
 pose proof (NpcDeepLdIqDeny.conflict _ _ H (Tap (id (deps b)) 32 None (page (deps b)) (idx (deps b))) (hit b) (anybits b)
   ltac:(destruct b;vm_compute;auto) ltac:(destruct b;vm_compute;reflexivity) ltac:(destruct b;vm_compute;reflexivity)) as M.
 pose proof (CsrIrq.lor _ _ H (id (conflict (bank b))) (page (conflict (bank b))) (idx (conflict (bank b)))
  (id (NpcDeepLdIqDeny.allbits b)) (id (anybits b)) _ _
    ltac:(destruct b;vm_compute;reflexivity)
    (tap_bit _ _ H (id (NpcDeepLdIqDeny.allbits b)) (page (NpcDeepLdIqDeny.allbits b)) (idx (NpcDeepLdIqDeny.allbits b)) ltac:(destruct b;vm_compute;auto)) M) as D.
 rewrite (ReadRoute.bit_value _ _ _ _ D),O,J.
 change (pick st 32 (Tap (id (deps b)) 32 None (page (deps b)) (idx (deps b)))) with (word st (id (deps b))).
 rewrite (K G). reflexivity.
Qed.
Lemma no_kill q : checked q -> (flag st 53563=true -> flag st (id (conflict q))=false) ->
  field (word st (id (valid_q (queue q)))) 0 1 = 1 ->
  B (id (survivor q)) true.
Proof.
  intros (U & C & _ & _ & _ & A & D & G & J & _) N V.
  pose proof (tap_bit _ _ H 53563 288 68 ltac:(vm_compute;auto)) as M. 
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) U)) as W.
  change (pick st 1 (oldest q)) with (field (word st (id (valid_q (queue q)))) 0 1) in W.
  rewrite V in W.
  pose proof (logical d st H _ _ _ true _ A W M) as X.
  pose proof (logical d st H _ _ _ _ (flag st (id (conflict q))) D X (tap_bit _ _ H _ _ _ C)) as Y.
  assert (Z0:flag st 53563 && flag st (id (conflict q))=false).
  { destruct (flag st 53563);[apply N|];reflexivity. }
  cbn [andb] in Y. rewrite Z0 in Y.
  assert (Z:B (id (stay q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  exact (logical d st H _ _ _ true true J W Z).
Qed.
Lemma done q : checked q ->
  (flag st (id (survivor q)) = true -> R (id (grant q)) = value 2 1) ->
  (flag st 53563=true -> flag st (id (conflict q))=false) ->
  field (word st (id (valid_q (queue q)))) 0 1 = 1 /\ word st (id (rem_q (queue q))) = 0 ->
  flag st (id (survivor q)) = true /\ flag st (id (complete q)) = true.
Proof.
  intros K P N [V M]. pose proof (no_kill q K N V) as X.
  pose proof (ReadRoute.bit_value _ _ _ _ X) as S. split;[exact S|]. specialize (P S).
  destruct K as (_ & _ & T & A & B1 & _ & _ & _ & _ & D & U & G & J & C).
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ T)) as F. rewrite M in F.
  pose proof (gate_neg _ _ H _ _ _ _ false D F) as W.
  pose proof (tap_bit _ _ H _ _ _ A) as Y.
  pose proof (tap_bit _ _ H _ _ _ B1) as Z.
  assert (E:B (id (any q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ U).
    unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y.
    rewrite X,Y. destruct (flag st (id (other_surv q)));reflexivity. }
  assert (I:R (id (selected q)) = value 2 1).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W,Z. unfold rd in P.
    rewrite W,Z,P. destruct (flag st (id (other_ripe q)));reflexivity. }
  assert (L:B (id (finish q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ J).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in I. rewrite I. reflexivity. }
  exact (ReadRoute.bit_value d st _ true (logical d st H _ _ _ true true C E L)).
Qed.
End Run.
End PipelineWakeMulDone.
