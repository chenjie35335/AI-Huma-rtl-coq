From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutReadZero HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutExLoadResponse HumaDutRobFlags.
Module PipelineLoadExtract.
Import ReadZero LoadLogic.
Definition high (w:Z) x:=if bitSlice x (w-1) w =? 1 then 2^(32-w)-1 else 0.
Definition extend w x:=parts (high w x) (bitSlice x 0 w) (32-w) w.
Definition extract op x :=
 if op=?3 then extend 8 x else if op=?4099 then extend 16 x else
 if op=?16387 then bitSlice x 0 8 else if op=?20483 then bitSlice x 0 16 else x.
Definition lane raw addr:=Z.shiftr raw (parts (bitSlice addr 0 2) 0 2 3) mod 2^32.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sign8 : word st 7238=high 8 (word st 7232).
Proof.
 set (t:=Tap 7232 32 (Some 7) 826 489).
 pose proof (RobFlags.bit_at d st H t ltac:(vm_compute;repeat constructor;discriminate)) as B.
 exact (ExLoadResponse.conditional _ _ H (L 7238 826 619) 24 _ (RV.lit 24 16777215) (RV.lit 24 0)
   _ 16777215 0 ltac:(lia) ltac:(vm_compute;reflexivity) B
   ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])).
Qed.
Lemma sign16 : word st 10730=high 16 (word st 7232).
Proof.
 set (t:=Tap 7232 32 (Some 15) 826 489).
 pose proof (RobFlags.bit_at d st H t ltac:(vm_compute;repeat constructor;discriminate)) as B.
 exact (ExLoadResponse.conditional _ _ H (L 10730 826 620) 16 _ (RV.lit 16 65535) (RV.lit 16 0)
   _ 65535 0 ltac:(lia) ltac:(vm_compute;reflexivity) B
   ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])).
Qed.
Theorem selection op:LoadHistory.loads op=true ->
 PipelineLoadWrite.data st op=Some (extract op (word st 7232)).
Proof.
 unfold LoadHistory.loads. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [<-|[<-|[<-|[<-| <-]]]];try reflexivity.
 - change (Some (parts (word st 10730) (bitSlice (word st 7232) 0 16) 16 16)=Some (extend 16 (word st 7232))).
   rewrite sign16. reflexivity.
 - change (Some (parts (word st 7238) (bitSlice (word st 7232) 0 8) 24 8)=Some (extend 8 (word st 7232))).
   rewrite sign8. reflexivity.
Qed.
End Circuit.
End PipelineLoadExtract.
