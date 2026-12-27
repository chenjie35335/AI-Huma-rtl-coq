From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
Module PipelineLoadExtend.
Import ArbBus.
Definition twice a:=Cat a a.
Definition sext (byte:bool) l :=
 let w:=if byte then 8 else 16 in let s:=Wire 1 (t l 32 (w-1)) in
 let b:=twice s in let f:=twice b in let e:=twice f in
 Cat (if byte then Cat s e else s) (Cat e (Cat f (Cat b (Cat s (Wire w (t l 32 0)))))).
Definition zext (byte:bool) l :=
 let w:=if byte then 8 else 16 in Cat (Zero (32-w)) (Wire w (t l 32 0)).
Lemma prepared byte l:atwidth l 32 -> valid (sext byte l) /\ valid (zext byte l).
Proof.
 intro W. destruct byte;cbv [sext zext twice valid width proper t Bus.page Bus.index size key offset];
 repeat split;first [exact W|lia].
Qed.
Lemma unsigned byte st l:
 val st (zext byte l)=bitSlice (word st (id l)) 0 (if byte then 8 else 16).
Proof.
 destruct byte.
 - set (x:=bitSlice (word st (id l)) 0 8).
   change (parts 0 x 24 8=x). assert (0<=x<2^8) by exact (bitSlice_bounds 0 8 _).
   rewrite PtwQuery.parts_add by lia. lia.
 - set (x:=bitSlice (word st (id l)) 0 16).
   change (parts 0 x 16 16=x). assert (0<=x<2^16) by exact (bitSlice_bounds 0 16 _).
   rewrite PtwQuery.parts_add by lia. lia.
Qed.
Lemma signed byte st l:
 val st (sext byte l)=PipelineLoadExtract.extend (if byte then 8 else 16) (word st (id l)).
Proof.
 destruct byte;cbv [sext twice val width pick t offset key PipelineLoadExtract.extend PipelineLoadExtract.high].
 - set (x:=word st (id l)).
   change (val st (sext true l)=parts (if bitSlice x 7 8=?1 then 16777215 else 0) (bitSlice x 0 8) 24 8).
   cbv [sext twice val width pick t offset key]. fold x.
   assert (Low:0<=bitSlice x 0 8<2^8) by exact (bitSlice_bounds 0 8 x). pose proof (bitSlice_bounds 7 8 x) as High.
   change (0<=bitSlice x 7 8<2) in High.
   assert (Cases:bitSlice x 7 8=0 \/ bitSlice x 7 8=1) by lia.
   change (bitSlice x (8-1) (8-1+1)) with (bitSlice x 7 8).
   change (bitSlice x 0 (0+8)) with (bitSlice x 0 8).
   destruct Cases as [->| ->];cbn [Z.eqb Pos.eqb];
   repeat rewrite PtwQuery.parts_add by (try lia;apply ArbBus.range;lia);lia.
 - set (x:=word st (id l)).
   change (val st (sext false l)=parts (if bitSlice x 15 16=?1 then 65535 else 0) (bitSlice x 0 16) 16 16).
   cbv [sext twice val width pick t offset key]. fold x.
   assert (Low:0<=bitSlice x 0 16<2^16) by exact (bitSlice_bounds 0 16 x). pose proof (bitSlice_bounds 15 16 x) as High.
   change (0<=bitSlice x 15 16<2) in High.
   assert (Cases:bitSlice x 15 16=0 \/ bitSlice x 15 16=1) by lia.
   change (bitSlice x (16-1) (16-1+1)) with (bitSlice x 15 16).
   change (bitSlice x 0 (0+16)) with (bitSlice x 0 16).
   destruct Cases as [->| ->];cbn [Z.eqb Pos.eqb];
   repeat rewrite PtwQuery.parts_add by (try lia;apply ArbBus.range;lia);lia.
Qed.
Definition ext (byte:bool) sign l:=VExprCond sign (expr (zext byte l)) (expr (sext byte l)).
Definition cast (byte u:bool) x:=let w:=if byte then 8 else 16 in
 if u then bitSlice x 0 w else PipelineLoadExtract.extend w x.
Theorem route d st byte sign u l v:
 observed d st -> atwidth l 32 -> drives v 32 (ext byte sign l) ->
 ev d st sign=NativeStore.value 1 (Z.b2z u) ->
 word st (id v)=cast byte u (word st (id l)).
Proof.
 intros H W D E.
 destruct (prepared byte l W) as [X Y].
 pose proof (ArbBus.evaluate _ _ _ H X) as S0.
 pose proof (ArbBus.evaluate _ _ _ H Y) as Z0.
 rewrite (signed byte st l) in S0. rewrite (unsigned byte st l) in Z0.
 replace (width (sext byte l)) with 32 in S0 by (destruct byte;reflexivity).
 replace (width (zext byte l)) with 32 in Z0 by (destruct byte;reflexivity).
 exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D E Z0 S0).
Qed.
End PipelineLoadExtend.
