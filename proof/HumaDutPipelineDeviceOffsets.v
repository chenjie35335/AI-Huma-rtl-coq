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
From Huma Require Import HumaDutPipelineLoadRealign HumaDutPipelinePeripheral HumaDutLoadHistory.
Module PipelineDeviceOffsets.
Import PipelineLoadExtract PipelineLoadRealign.
Definition accepts op z a b:=
 let fits:=LoadHistory.bits op+8*b<=?32 in
 if a=?b then if fits then PipelinePeripheral.valid op z else z<2^(32-8*b)
 else z=0 \/ (a<b /\ fits=true /\ (op=3 \/ op=4099) /\ z=4294967295).
Definition shifted z a b:=((z*2^(8*a) mod 4294967296)/2^(8*b)) mod 4294967296.
Lemma sx8 y:extend 8 y=if (y/128 mod 2=?1) then 4294967040+y mod 256 else y mod 256.
Proof.
 unfold extend,high. rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
 destruct (_ =? 1);
 rewrite ExMulProduct.parts_add by (try lia;apply Z.mod_pos_bound;lia);reflexivity.
Qed.
Lemma sx16 y:extend 16 y=if (y/32768 mod 2=?1) then 4294901760+y mod 65536 else y mod 65536.
Proof.
 unfold extend,high. rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
 destruct (_ =? 1);
 rewrite ExMulProduct.parts_add by (try lia;apply Z.mod_pos_bound;lia);reflexivity.
Qed.
Local Ltac bounds x y :=
 pose proof (Z.div_mod x y ltac:(lia));pose proof (Z.mod_pos_bound x y ltac:(lia)).
Local Ltac solve_case :=
 match goal with |- ?z=extract ?op (shifted ?z ?a ?b) <-> _ =>
 let s:=eval vm_compute in (2^(8*a)) in let t:=eval vm_compute in (2^(8*b)) in
 let r:=constr:((z*s) mod 4294967296) in let u:=constr:(r/t) in let v:=constr:(u mod 4294967296) in
 bounds (z*s) 4294967296;bounds r t;bounds u 4294967296;
 lazymatch op with
 | 3 => bounds v 128;bounds (v/128) 2;bounds v 256
 | 4099 => bounds v 32768;bounds (v/32768) 2;bounds v 65536
 | 16387 => bounds v 256
 | 20483 => bounds v 65536
 | _ => idtac end end;
 unfold accepts,PipelinePeripheral.valid,LoadHistory.bits,extract,shifted;
 cbn [Z.eqb Pos.eqb Z.leb Z.compare Pos.compare Pos.compare_cont Z.mul Pos.mul Z.add Pos.add Pos.add_carry Pos.succ];
 try rewrite sx8;try rewrite sx16;
 repeat rewrite bitSlice_alt by lia; unfold bitSlice';
 repeat match goal with
 | |- context [2 ^ ?n] => let v:=eval vm_compute in (2^n) in change (2^n) with v
 end;
 try (destruct (_ =? 1) eqn:Sign;[apply Z.eqb_eq in Sign|apply Z.eqb_neq in Sign]);
 repeat rewrite Z.div_1_r in *;split;intros;intuition lia.
Lemma offsets op z a b:LoadHistory.loads op=true -> 0<=z<4294967296 ->
 0<=a<4 -> 0<=b<4 ->
 (z=extract op (shifted z a b) <-> accepts op z a b).
Proof.
 intros K R A B. unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 assert (X:a=0 \/ a=1 \/ a=2 \/ a=3) by lia.
 assert (Y:b=0 \/ b=1 \/ b=2 \/ b=3) by lia. clear A B.
 destruct K as [<-|[<-|[<-|[<-| <-]]]].
 - destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];solve_case.
 - destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];solve_case.
 - destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];solve_case.
 - destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];solve_case.
 - destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];solve_case.
Qed.
Theorem exact op z a b:LoadHistory.loads op=true -> 0<=z<2^32 ->
 (z=extract op (lane (position z a) b) <-> accepts op z (a mod 4) (b mod 4)).
Proof.
 intros K R. unfold lane,position. rewrite offset. unfold off.
 rewrite Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by
  (pose proof (Z.mod_pos_bound a 4 ltac:(lia));pose proof (Z.mod_pos_bound b 4 ltac:(lia));lia).
 apply offsets;try assumption;apply Z.mod_pos_bound;lia.
Qed.
End PipelineDeviceOffsets.
