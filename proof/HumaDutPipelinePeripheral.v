From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutExMulProduct HumaDutPipelineLoadExtract.
Module PipelinePeripheral.
Import PipelineLoadExtract.
Definition valid op x :=
 if op=?3 then (0<=x<128 \/ 4294967168<=x<4294967296) else
 if op=?4099 then (0<=x<32768 \/ 4294934528<=x<4294967296) else
 if op=?16387 then 0<=x<256 else if op=?20483 then 0<=x<65536 else True.
Lemma exact op x : x=extract op x <-> valid op x.
Proof.
 unfold extract,valid. destruct (op=?3);[|destruct (op=?4099)].
 1,2:unfold extend,high; rewrite !bitSlice_alt by lia; unfold bitSlice';
   rewrite Z.div_1_r; destruct (_ =? 1) eqn:H;
   [apply Z.eqb_eq in H|apply Z.eqb_neq in H];
   rewrite ExMulProduct.parts_add by (try lia;apply Z.mod_pos_bound;lia).
 1-4:repeat match goal with |- context [2 ^ ?n] => let v:=eval vm_compute in (2^n) in change (2^n) with v end;
 repeat match type of H with context [2 ^ ?n] => let v:=eval vm_compute in (2^n) in change (2^n) with v in H end; try change (16777216 - 1) with 16777215; try change (65536 - 1) with 65535.
 1,2:pose proof (Z.div_mod x 128 ltac:(lia));pose proof (Z.div_mod (x/128) 2 ltac:(lia));pose proof (Z.div_mod x 256 ltac:(lia));pose proof (Z.div_div x 128 2 ltac:(lia) ltac:(lia)) as D;change (128*2) with 256 in D;pose proof (Z.mod_pos_bound x 128 ltac:(lia));pose proof (Z.mod_pos_bound (x/128) 2 ltac:(lia));split;[lia|intros [B|B];lia].
 1,2:pose proof (Z.div_mod x 32768 ltac:(lia));pose proof (Z.div_mod (x/32768) 2 ltac:(lia));pose proof (Z.div_mod x 65536 ltac:(lia));pose proof (Z.div_div x 32768 2 ltac:(lia) ltac:(lia)) as D;change (32768*2) with 65536 in D;pose proof (Z.mod_pos_bound x 32768 ltac:(lia));pose proof (Z.mod_pos_bound (x/32768) 2 ltac:(lia));split;[lia|intros [B|B];lia].
 destruct (op=?16387);[|destruct (op=?20483);[|split;auto]];
 rewrite bitSlice_alt by lia; unfold bitSlice'; rewrite Z.div_1_r.
 all:split;[intro E;rewrite E at 1 2;apply Z.mod_pos_bound;lia|intro B;symmetry;apply Z.mod_small;exact B].
Qed.
End PipelinePeripheral.
