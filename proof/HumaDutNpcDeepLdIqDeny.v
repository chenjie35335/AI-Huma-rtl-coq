From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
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

From Huma Require Import HumaDutCsrIrq HumaDutExDiv.

From Huma Require Import HumaDutExDivTrace HumaDutStqFastTypeQBHeldDiv.

From Huma Require Import HumaDutExLoadMux.
Module NpcDeepLdIqDeny.
Import ExDiv.
Definition lane (b:bool) := if b then ExDiv.lane1 else ExDiv.lane0.
Definition deps (b:bool):= if b then L 236929 849 957 else L 236916 849 944.
Definition alarm (b:bool):=if b then L 56881 295 65 else L 56802 295 64.
Definition allbits (b:bool):=if b then L 56882 295 72 else L 56803 295 70.
Definition hit (b:bool):=if b then L 56883 295 73 else L 56804 295 71.
Definition anybits (b:bool):=if b then L 56884 296 120 else L 56805 296 119.
Definition gate (b:bool):=if b then L 56885 297 825 else L 56806 297 824.
Lemma checked b : checks (lane b).
Proof. destruct b;[exact checked1|exact checked0]. Qed.
Lemma alive init env s p c :
 DutTrace.legal init env s (S p) -> checks c ->
 flag (fst(s p)) (id (accept c))=false -> flag (fst(s(S p))) (id (busy c))=true ->
 flag (fst(s p)) (id (busy c))=true /\ flag (fst(s p)) (id (kill c))=false.
Proof.
 intros L C A B. destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&Y).
 destruct (control _ _ H c _ _ StqFastTypeQBHeldDiv.dummy (DC.load StqFastTypeQBHeldDiv.dummy)
   (0,0) C U Y) as [_ [F [_ [Q _]]]].
 unfold ExDivTrace.st in Q,F. rewrite Q,andb_true_iff in B. destruct B as [_ B].
 unfold DC.busy_d in B. rewrite <-F,A,orb_false_l in B.
 pose proof (proj1 (andb_prop _ _ B)) as V.
 unfold DC.live,state,drive in V. cbn [DC.busy DC.cancel] in V.
 destruct (flag (fst(s p)) (id (busy c))), (flag (fst(s p)) (id (kill c)));try discriminate;split;reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma conflict x m b :
  proper 32 x ->
  drives m 32 (VExprBinOp VBinBAnd (tap_expr 32 x) (node 53565)) ->
  drives b 1 (VExprUniOp VUniOr (op m)) ->
  B (id b) (negb (Z.land (pick st 32 x) (word st 53565) =? 0)).
Proof.
  intros X M T. destruct (good_tap _ _ H 32 x ltac:(lia) X) as [V A].
  destruct (PhysicalPc.get _ _ H 53565 32 288 69 ltac:(vm_compute;auto)) as [W D].
  set (r:=Z.land (pick st 32 x) (word st 53565)).
  assert (L:r mod 2^32=r).
  { unfold r. rewrite <- Z.land_ones,<- Z.land_assoc,Z.land_ones,(Z.mod_small _ _ W) by lia. reflexivity. }
  assert (G:rd d st (id m)=value 32 r).
  { apply (compute _ _ H _ _ _ _ _ _ M). apply Pack.resize_same;[lia| |].
    - rewrite <- L. apply Z.mod_pos_bound;lia.
    - unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A.
      change (ev d st (node 53565) = value 32 (word st 53565)) in D. rewrite D.
      change (value 32 (Z.land ((pick st 32 x mod 2^32) mod 2^32) ((word st 53565 mod 2^32) mod 2^32)) = value 32 r).
      rewrite !Z.mod_mod,(Z.mod_small _ _ V),(Z.mod_small _ _ W) by lia. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,op,node,RV.resize,RV.cast.
  cbn [evalExpr]. unfold rd in G. rewrite G.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (r mod 2^32 =? 0))))) =
    value 1 (Z.b2z (negb (r =? 0)))).
  rewrite L. destruct (r =? 0);reflexivity.
Qed.

Lemma clear b : flag st (id (busy (lane b)))=true -> flag st (id (kill (lane b)))=false ->
 flag st 89879=false /\ (flag st 236994=true -> Z.land (word st (id (deps b))) (word st 165934)=0).
Proof.
 intros F K. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as Z.
 pose proof (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _ ltac:(vm_compute;reflexivity)
   Z (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as U.
 pose proof (CsrIrq.land _ _ H (id (alarm b)) (page (alarm b)) (idx (alarm b)) (id (busy (lane b))) 53563 _ _
    ltac:(destruct b;vm_compute;reflexivity) (tap_bit _ _ H _ _ _ (proj1 (checked b))) U) as A.
 pose proof (conflict (Tap (id (deps b)) 32 None (page (deps b)) (idx (deps b))) (hit b) (anybits b)
   ltac:(destruct b;vm_compute;auto) ltac:(destruct b;vm_compute;reflexivity) ltac:(destruct b;vm_compute;reflexivity)) as M.
 pose proof (CsrIrq.lor _ _ H (id (gate b)) (page (gate b)) (idx (gate b)) (id (allbits b)) (id (anybits b)) _ _
    ltac:(destruct b;vm_compute;reflexivity)
    (tap_bit _ _ H (id (allbits b)) (page (allbits b)) (idx (allbits b)) ltac:(destruct b;vm_compute;auto)) M) as D.
 pose proof (CsrIrq.land _ _ H (id (kill (lane b))) (page (kill (lane b))) (idx (kill (lane b))) (id (alarm b)) (id (gate b)) _ _
    ltac:(destruct b;vm_compute;reflexivity) A D) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ V),F,andb_true_l in K.
 pose proof (LoadLogic.mux _ _ H 53565 288 69 32 89879 (RV.lit 32 4294967295) (node 165934) _ 4294967295 _
   ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H 165934 32 14 707 ltac:(vm_compute;auto))) as X.
 destruct (flag st 89879) eqn:J.
 - assert (B0:rd d st (id (allbits b))=value 1 1).
   { apply (Frame.compute _ _ H (id (allbits b)) 1 (page (allbits b)) (idx (allbits b)) (VExprUniOp VUniAnd (node 53565))
        _ ltac:(destruct b;vm_compute;reflexivity)).
     pose proof (proj2 X) as P. change (ev d st (node 53565)=value 32 4294967295) in P.
     unfold ev,node,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite P. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ true B0),orb_true_l in K. discriminate.
 - split;[reflexivity|]. intros E. rewrite E,orb_true_r,andb_true_l,orb_false_iff in K.
   pose proof (proj2 K) as Y. rewrite negb_false_iff,Z.eqb_eq in Y.
   assert (W:word st 53565=word st 165934) by exact (ExLoadMux.write _ _ H (L 53565 288 69) 32 _ ltac:(vm_compute;auto) (proj2 X)). rewrite W in Y. exact Y.
Qed.
End Logic.
End NpcDeepLdIqDeny.
