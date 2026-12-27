From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutStqWrite HumaDutWalkNextBarePhase HumaDutPtwNextDrobStep.
Import StqWrite ArbBus.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcArbiter HumaDutPipelineLoadHeldMmLlcDispatch
 HumaDutPipelineLoadHeldMmLlcPreempt HumaDutPipelineLoadHeldMmLlcSliceNew.
Module PipelineLoadHeldMmLlcOrigin.
Import PipelineLoadHeldMmLlcDispatch.
Lemma selected d st (H:observed d st):flag st 198334=true -> word st 268507=3.
Proof.
 intro A.
 pose proof (CsrIrq.land _ _ H 198334 415 8 198333 197738 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198333 407 344 ltac:(vm_compute;auto))
  (tap_bit _ _ H 197738 382 219 ltac:(vm_compute;auto))) as W198334.
 rewrite (ReadRoute.bit_value _ _ _ _ W198334),andb_true_iff in A. destruct A as [A P198334].
 pose proof (CsrIrq.land _ _ H 198333 407 344 198329 198332 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198329 402 37 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198332 405 6 ltac:(vm_compute;auto))) as W198333.
 rewrite (ReadRoute.bit_value _ _ _ _ W198333),andb_true_iff in A. destruct A as [A P198333].
 pose proof (CsrIrq.land _ _ H 198329 402 37 198327 198328 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198327 395 18 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198328 385 152 ltac:(vm_compute;auto))) as W198329.
 rewrite (ReadRoute.bit_value _ _ _ _ W198329),andb_true_iff in A. destruct A as [A P198329].
 pose proof (CsrIrq.land _ _ H 198327 395 18 198325 198326 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198325 385 137 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198326 392 3 ltac:(vm_compute;auto))) as W198327.
 rewrite (ReadRoute.bit_value _ _ _ _ W198327),andb_true_iff in A. destruct A as [A P198327].
 pose proof (CsrIrq.land _ _ H 198325 385 137 198323 198324 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198323 338 90 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198324 383 985 ltac:(vm_compute;auto))) as W198325.
 rewrite (ReadRoute.bit_value _ _ _ _ W198325),andb_true_iff in A. destruct A as [A P198325].
 pose proof (CsrIrq.land _ _ H 198323 338 90 198320 198322 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198320 332 80 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198322 117 449 ltac:(vm_compute;auto))) as W198323.
 rewrite (ReadRoute.bit_value _ _ _ _ W198323),andb_true_iff in A. destruct A as [A P198323].
 pose proof (CsrIrq.land _ _ H 198320 332 80 198319 198452 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198319 268 343 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198452 327 127 ltac:(vm_compute;auto))) as W198320.
 rewrite (ReadRoute.bit_value _ _ _ _ W198320),andb_true_iff in A. destruct A as [A P198320].
 pose proof (CsrIrq.land _ _ H 198319 268 343 198317 198318 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 198317 107 51 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198318 267 957 ltac:(vm_compute;auto))) as W198319.
 rewrite (ReadRoute.bit_value _ _ _ _ W198319),andb_true_iff in A. destruct A as [A P198319].
 pose proof (CsrIrq.land _ _ H 198317 107 51 194514 198316 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 194514 102 604 ltac:(vm_compute;auto))
  (tap_bit _ _ H 198316 67 309 ltac:(vm_compute;auto))) as W198317.
 rewrite (ReadRoute.bit_value _ _ _ _ W198317),andb_true_iff in A. destruct A as [A P198317].
 pose proof (CsrIrq.land _ _ H 194514 102 604 194522 194513 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 194522 67 248 ltac:(vm_compute;auto))
  (tap_bit _ _ H 194513 16 341 ltac:(vm_compute;auto))) as W194514.
 rewrite (ReadRoute.bit_value _ _ _ _ W194514),andb_true_iff in A. destruct A as [A P194514].

 pose proof (PtwHit.equal _ _ H 194513 16 341 2 (node 268507) (RV.lit 2 3) _ 3
   ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 268507 2 871 1244 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ Y),Z.eqb_eq in P194514. exact P194514.
Qed.
Definition invariant st:=(word st 268507=3 -> word st 268505=0) /\ word st 268528=0.
Lemma step init env s j:DutTrace.legal init env s (S j) ->
 ((0<j)%nat -> invariant (fst(s j))) -> invariant (fst(s(S j))).
Proof.
 intros L J.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U 2 (Tap 268507 2 None 871 1244) (Tap 276785 625 (Some 621) 519 143) ltac:(vm_compute;repeat constructor;discriminate)) as M.
 pose proof (Capture.capture _ _ _ H U 4 (Tap 268505 4 None 871 1242) (Tap 276785 625 (Some 577) 519 143) ltac:(vm_compute;repeat constructor;discriminate)) as A.
 pose proof (Capture.capture _ _ _ H U 4 (Tap 268528 4 None 871 1265) (Tap 276787 184 (Some 1) 776 5) ltac:(vm_compute;repeat constructor;discriminate)) as B.
 unfold invariant. cbn [pick offset key] in M,A,B. rewrite M,A,B.
 change (coherent (word (fst(s j)) 276785) /\ cut (word (fst(s j)) 276787) 1 4=0).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (e&G&R&D).
 pose proof (R _ _ _ Retire.reset_row) as E.
 change (rd e (fst(s j)) 2=sfind 2 (env j)) in E.
 destruct (D _ _ _ Retire.reset_row) as (v&W&X).
 change (sfind 2 (env j)=value 1 v) in X. change (0<=v<2) in W. rewrite X in E.
 assert (V:routed e (fst(s j))).
 { intros f p n T. unfold input_at in T.
   destruct (row_at inputs p n) as [[h w b addr r]|] eqn:Y;[|contradiction].
   destruct addr;[contradiction|]. change (h=f) in T. subst f.
   destruct (D _ _ _ Y) as [u [_ Z]]. eexists. exact (eq_trans (R _ _ _ Y) Z). }
 assert (v=0 \/ v=1) as [->| ->] by lia.
 - rewrite (ArbBus.driven e _ (Wire 625 (Tap 276970 625 None 517 321)) 276785 519 143 false G E
    ltac:(vm_compute;repeat constructor;discriminate) ltac:(change (0<625);lia) ltac:(vm_compute;reflexivity)).
   rewrite (ArbBus.driven e _ PipelineLoadHeldMmLlcSlice.last 276787 776 5 false G E
    (proj2 PipelineLoadHeldMmLlcSlice.cert) ltac:(change (0<184);lia) ltac:(vm_compute;reflexivity)).
   split;[unfold coherent;discriminate|reflexivity].
 - assert (P:(0<j)%nat).
   { destruct j;[|lia]. destruct L as (m&ins&outs&r&T&Z&Y&Q&_&[_ R0]&_).
     change (sfind 2 (env O)=value 1 0) in R0. rewrite R0 in X. discriminate. }
   destruct (J P) as [I0 I1].
   pose proof (PipelineLoadHeldMmLlcPreempt.silent _ _ G I0 I1) as C.
   split;[|exact (PipelineLoadHeldMmLlcSlice.zero _ _ true G V E C)].
   rewrite (ArbBus.driven e _ (Wire 625 (Tap 276970 625 None 517 321)) 276785 519 143 true G E
    ltac:(vm_compute;repeat constructor;discriminate) ltac:(change (0<625);lia) ltac:(vm_compute;reflexivity)).
   exact (send _ _ G V (before _ _ G I0) C).
Qed.
Theorem zero init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat):
 let st:=fst(s k) in word st 198345=3 -> word st 198376=0.
Proof.
 assert (J:invariant (fst(s k))).
 { induction k as [|k IH];[lia|]. apply (step _ _ _ _ L). exact (IH (DutEdge.previous _ _ _ _ L)). }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 intros st M. destruct (PipelineLoadHeldMmLlcArbiter.master _ _ H M) as [A B].
 exact (PipelineLoadHeldMmLlcArbiter.result _ _ H (proj1 J (selected _ _ H A)) B).
Qed.
End PipelineLoadHeldMmLlcOrigin.

