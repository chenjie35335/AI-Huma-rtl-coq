From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus Select.
From Huma Require Import HumaDutCapture HumaDutEdge.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchDecodeBus.
Import MatchFront.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFaCount.
Import FaCount MatchDecodeBus.
Module NpcDeepJalFaPointers.
Definition rp st:=word st 260589.
Definition wp st:=word st 260590.
Definition hd st:=if PtabCount.clear st then wp st else (rp st+Z.b2z (take st)) mod 16.
Definition tl st:=(wp st-Z.b2z (drop st)+Z.b2z (push st)) mod 16.
Lemma wires d st : observed d st ->
 good d st 4 (node 160241) (hd st) /\ good d st 4 (node 160239) (tl st).
Proof.
 intro H.
 pose proof (PhysicalPc.get _ _ H 260589 4 866 26 ltac:(vm_compute;auto)) as R.
 pose proof (PhysicalPc.get _ _ H 260590 4 866 27 ltac:(vm_compute;auto)) as W.
 pose proof (FrontCount.step d st H 4 160238 348 796 260590 160234 _ _ false ltac:(auto)
  ltac:(vm_compute;reflexivity) W (tap_bit _ _ H 160234 346 744 ltac:(vm_compute;auto))) as D.
 pose proof (FrontCount.step d st H 4 160239 361 7 160238 158764 _ _ true ltac:(auto)
  ltac:(vm_compute;reflexivity) D (tap_bit _ _ H 158764 360 170 ltac:(vm_compute;auto))) as U.
 pose proof (FrontCount.step d st H 4 160240 357 418 260589 160230 _ _ true ltac:(auto)
  ltac:(vm_compute;reflexivity) R (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto))) as V.
 split.
 - exact (mux _ _ H 160241 358 405 4 158743 (node 260590) (node 160240) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (PtabCount.clearing _ _ H) W V).
 - change (good d st 4 (node 160239) (((wp st-Z.b2z (drop st)) mod 16+Z.b2z (push st)) mod 16)) in U. rewrite Z.add_mod_idemp_l in U by lia. exact U.
Qed.
Lemma transition init env s j:
 DutTrace.legal init env s (S j) ->
 let st:=cycle s j in let nxt:=cycle s (S j) in
 size nxt=(if powered (env j) then count st else 0) /\
 rp nxt=(if powered (env j) then hd st else 0) /\
 wp nxt=(if powered (env j) then tl st else 0).
Proof.
 intros L st nxt. destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (wires _ _ H) as [V W]. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G Y]].
 split;[exact (FaCount.transition _ _ _ _ L)|]. split.
 - refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 329618 359 166 4 160241 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B V ltac:(auto))).
   exact (Capture.capture _ _ _ G Y 4 (Tap 260589 4 None 866 26) (Tap 329618 4 None 359 166) ltac:(vm_compute;repeat constructor;discriminate)).
 - refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 329617 365 304 4 160239 _ _ H ltac:(lia) ltac:(vm_compute;reflexivity) B W ltac:(auto))).
   exact (Capture.capture _ _ _ G Y 4 (Tap 260590 4 None 866 27) (Tap 329617 4 None 365 304) ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End NpcDeepJalFaPointers.
