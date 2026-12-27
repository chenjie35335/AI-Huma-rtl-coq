From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutMatchFtqLogic HumaDutEdge HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbMemory HumaDutCapture HumaDutPtwNextDWrite HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutRetire HumaDutInput HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDLayout HumaDutPtwNextAligned.
From Huma Require Import HumaDutNpcDeepStaTlbHistory HumaDutPipelineDataForm HumaDutPipelineDataChain HumaDutPipelineDataHeight HumaDutPtwNextDPaths HumaDutPtwNextDChoice HumaDutPtwNext HumaDutReadRoute HumaDutStqWrite.
Module PipelineDataHistory.
Import NpcDeepStaTlbBitmap NpcDeepStaTlbWrite PipelineDataForm PtwDPaths PtwDChoice.
Lemma field_vpn d st (H:observed d st) (U:routed d st) :flag st 90018=true ->
 StqWrite.cut (word st 284384) 30 20=word st 271558.
Proof.
 intro W.
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H 90018 807 400
   (tap_expr 1 (Tap 284384 122 (Some 61) 807 378)) (node 90017) _ _
   ltac:(vm_compute;reflexivity) (ctrl d st H (Tap 284384 122 (Some 61) 807 378) ltac:(split;[vm_compute;auto|cbn [size offset];lia]))
   (tap_bit _ _ H 90017 302 527 ltac:(vm_compute;auto)))) as T.
 rewrite T in W. apply andb_prop in W as [W _]. change (sense st (284384,61)=true) in W.
 exact (PipelineDataChain.field_vpn _ _ H U W).
Qed.
Theorem tags init env s j q t:DutTrace.legal init env s j ->
 0<=q<64 -> present (fst(s j)) q=true -> PtwDWrite.last_write s j q t ->
 vpn (fst(s j)) q=word (fst(s t)) 271558 /\ depth (fst(s j)) q=word (fst(s t)) 271553.
Proof.
 induction j as [|j IH];intros L Q V [J [X Y]];[lia|].
 destruct (NpcDeepStaTlbHistory.prior _ _ _ _ _ L Q V) as [R B].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (NpcDeepStaTlbWrite.sync _ _ _ _ q P R) as E.
 destruct (PipelineDataForm.step _ _ _ _ _ L Q) as [A F]. rewrite A,F.
 destruct (Nat.eq_dec t j) as [->|D].
 - rewrite <- E in X. rewrite X. apply andb_prop in X as [X _].
   destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
   exact (conj (field_vpn _ _ H U X) (PipelineDataHeight.depth _ _ H U)).
 - assert (T:write (fst(s j)) q=false) by (rewrite E;apply Y;lia).
   rewrite T. destruct B as [B|B];[|congruence].
   apply IH;[assumption|assumption|assumption|]. split;[lia|]. split;[exact X|]. intros;apply Y;lia.
Qed.
End PipelineDataHistory.
