From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutMatchDecodeBus HumaDutRobFlags.

Import ExMulCapture.

From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutReclaim HumaDutGprPermit.
Module PipelineWriteBits.
Definition nthBit st k i:=Z.testbit (word st k) (Z.of_nat i-14).
Definition line7 l i:=t l 7 (Z.of_nat i-14).
Definition pack7 (x y z a b c f:link):=
 let v:=fun l=>ArbBus.Wire 1 (direct l 1) in let j:=ArbBus.Cat in
 j (j (v x) (j (v y) (v z))) (j (j (v a) (v b)) (j (v c) (v f))).
Lemma drive d st l e u (j:bool) x y : observed d st -> Select.good d st 7 e x -> Select.good d st 7 u y ->
 drives l 7 (VExprBinOp (if j then VBinBAnd else VBinBOr) e u) ->
 word st (id l)=(if j then Z.land x y else Z.lor x y).
Proof.
 intros H [X V] [Y W] D.
 assert (B:0<=(if j then Z.land x y else Z.lor x y)<2^7).
 { destruct j.
   - apply HumaStoreChecker.bitwise_bounded with (bits_op:=andb);[exact Z.land_spec|reflexivity|lia|exact X|exact Y].
   - apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);[exact Z.lor_spec|reflexivity|lia|exact X|exact Y]. }
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D)).
 apply (Frame.compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact B|].
 unfold ev in *. cbn [evalExpr]. rewrite V,W.
 destruct j.
 - change (value 7 (Z.land (x mod 2^7 mod 2^7) (y mod 2^7 mod 2^7)) = value 7 (Z.land x y)).
   now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
 - change (value 7 (Z.lor (x mod 2^7 mod 2^7) (y mod 2^7 mod 2^7)) = value 7 (Z.lor x y)).
   now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma out d st b i l:observed d st -> (14<=i<18)%nat -> ArbBus.valid b -> ArbBus.width b=7 ->
 ArbBus.field b (Z.of_nat i-14) 1=Some (Some (direct l 1)) ->
 Z.testbit (ArbBus.val st b) (Z.of_nat i-14)=flag st (id l).
Proof.
 intros H I V W E. rewrite <-Reclaim.extract by lia.
 rewrite (ArbBus.slice _ _ b (Z.of_nat i-14) 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) E :
  bitSlice (ArbBus.val st b) (Z.of_nat i-14) (Z.of_nat i-14+1)=word st (id l)). reflexivity.
Qed.
Lemma tap7 d st l i:observed d st -> (14<=i<18)%nat -> proper 1 (line7 l i) ->
 ev d st (tap_expr 1 (line7 l i))=value 1 (Z.b2z (nthBit st (id l) i)).
Proof.
 intros H I P. unfold nthBit. rewrite <-Reclaim.extract by lia. exact (RobFlags.bit_at _ _ H _ P).
Qed.
Lemma clocked init env s j i k a v:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 Capture.ff 7 (direct k 7) (direct a 7) -> drives a 7 (keep 7 (op v)) -> atwidth v 7 ->
 nthBit (fst(s(S j))) (id k) i=true ->
 (0<j)%nat /\ MatchDecodeBus.powered (env j)=true /\ nthBit (fst(s j)) (id v) i=true.
Proof.
 intros L I C A B. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e [E T]].
 destruct (PhysicalPc.get _ _ E _ _ _ _ B) as [V W].
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as M.
 change (word (fst(s(S j))) (id k)=word (fst(s j)) (id a)) in M.
 unfold nthBit. rewrite M,(ExLoadMux.write _ _ E _ _ _ (width_of _ _ _ A)
   (masked_value _ _ E _ _ _ _ _ A ltac:(lia) V T W)).
 destruct (MatchDecodeBus.powered (env j)) eqn:X.
 - intro F. split;[|auto]. destruct j;[rewrite (GprPermit.reset0 _ _ _ _ L) in X;discriminate|lia].
 - rewrite Z.bits_0;discriminate.
Qed.
End PipelineWriteBits.
