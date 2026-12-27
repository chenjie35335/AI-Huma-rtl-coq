From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineWriteReq HumaDutCapture HumaDutExLoadAgSelect HumaDutStq
 HumaDutExMulCapture. Import ExMulCapture.
From Huma Require Import HumaDutPipelineDcwPins.
From Huma Require Import HumaDutPipelineDcwLaunch HumaDutPipelineDcwCone HumaDutPipelineDcwCert.
Module PipelineDcwBridge.
Import PipelineDcwPins NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage PipelineWriteReq.
Definition pin l := Stq.Pin (id l) (ReadZero.page l) (idx l).
Definition cases i:= let p:=pins i in
 [(id (PipelineDcwPins.pf p),false);(id (miss p),false);(id (ffcam p),false);(id (ffblk p),false);
  (id (ffio p),false);(id (act (line i)),true)].
Lemma signals i:(14<=i<18)%nat -> PipelineDcwCert.guards i=cases i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Theorem transition init env s j i d:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 flag (fst(s j)) (id (send (row i)))=true -> observed d (fst(s(S j))) ->
 flag (fst(s(S j))) (id (act (line i)))=true /\
 PipelineDcwCone.controls d (fst(s(S j))) (PipelineDcwCert.guards i).
Proof.
 intros L I S0 H.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g Y].
 destruct (PipelineDcwLaunch.sent _ _ Y _ I S0) as (A&B&C&D&E).
 destruct (registers _ _ _ _ _ L I) as [_ [T F]].
 rewrite A in F. split;[exact F|]. rewrite (signals _ I).
 destruct (wires i I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&XI&XC&XB&TI&TC&TB&Z&V&P&M).
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [J U]].
 set (aft:=fst(s(S j))) in *.
 assert (copy:forall l b, Capture.ff 1 (direct l 1) (direct b 1) ->
  flag (fst(s j)) (id b)=false -> flag aft (id l)=false).
 { intros l b K R. pose proof (Capture.capture _ _ _ J U _ _ _ K) as X.
   change (word aft (id l)=word (fst(s j)) (id b)) in X. unfold flag in *. rewrite X;exact R. }
 pose proof (tap_bit _ _ H _ _ _ TI) as RI. rewrite (copy _ _ XI B) in RI.
 pose proof (tap_bit _ _ H _ _ _ TC) as RC. rewrite (copy _ _ XC C) in RC.
 pose proof (tap_bit _ _ H _ _ _ TB) as RB. rewrite (copy _ _ XB D) in RB.
 pose proof (tap_bit _ _ H _ _ _ V) as RV. rewrite F in RV.
 destruct (verified _ I) as (_&_&_&W&_). rewrite <-W,E in T.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (PipelineDcwPins.pf (pins i))) 2 _ _ _ 2 P
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RP.
 pose proof (ExLoadAgSelect.equal _ _ H (pin (miss (pins i))) 2 _ _ _ 1 M
   (PhysicalPc.get _ _ H _ _ _ _ Z) ltac:(split;[lia|reflexivity])) as RM.
 rewrite T in RP,RM.
 intros k b U0. cbn [cases In] in U0.
 destruct U0 as [Q|[Q|[Q|[Q|[Q|[Q|[]]]]]]];injection Q as <- <-;
 [exact RP|exact RM|exact RC|exact RB|exact RI|exact RV].
Qed.
End PipelineDcwBridge.
