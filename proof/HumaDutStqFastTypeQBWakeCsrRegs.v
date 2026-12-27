From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutGprPermitTree.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast.
From Huma Require Import HumaDutGprPositivePins HumaDutStqFastTypeQBDFlow.
From Huma Require Import HumaDutStqFastTypeQBDFloatPins HumaDutGprPositiveOp HumaDutGprPositivePins
 HumaDutStqFastTypeQBDFlow.
From Huma Require Import HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDRat
 HumaDutMatchDecodeBus HumaDutStqWrite HumaDutPc HumaDutTrace HumaDutEdge HumaDutGprPermit.
Module StqFastTypeQBWakeCsrRegs.
Import GprPositivePins GprPositiveOp StqFastTypeQBDFloatPins StqFastTypeQBDFlow.
Lemma address d st i: observed d st -> (i<8)%nat -> 0<=word st (id (source_addr i))<32.
Proof.
 intros H I. destruct (StqFastTypeQBDFloatPins.each _ I) as [_ [D _]].
 destruct (GprPermitPins.each _ I) as [Q [V _]].
 pose proof (tap_bit _ _ H _ _ _ V) as Y.
 destruct (piece_value _ _ H _ Q 31 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [B P].
 pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl P) as R.
 unfold parts in R. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ B) in R by lia.
 set (u:=pick st 5 (t (GprPermitTree.queue (GprPermitPins.port i)) 43 31)) in *.
 set (b:=flag st (id (GprPermitTree.valid (GprPermitPins.port i)))) in *.
 assert (G:good d st 6 (op (source_addr i)) (if b then u else 0)).
 { split;[destruct b;lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct b;lia|].
   unfold ev,operand,band,mask6,op,join,node,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in Y. cbn [evalExpr sfbits] in R. change (1+5) with 6 in R. rewrite R,Y.
   destruct b.
   - change (value 6 (Z.land (u mod 2^6 mod 2^6) (Z.ones 6))=value 6 u).
     now rewrite Z.land_ones,!Z.mod_mod,Z.mod_small by lia.
   - change (value 6 (Z.land (u mod 2^6 mod 2^6) 0)=value 6 0). now rewrite Z.land_0_r. }
 rewrite (MatchFtqBus.same _ _ _ _ _ G). destruct b;lia.
Qed.
Lemma decoded init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> 0<=StqFastTypeQBDLookup.rd (fst(s(S j))) i<32.
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Z:0<=db Rd (fst(s(S j))) i<32).
 { clear H d. induction j as [|j IH];rewrite (latchD _ _ _ _ _ Rd L I).
   - rewrite (GprPermit.reset0 _ _ _ _ L). lia.
   - destruct (MatchDecodeBus.powered _);[|lia]. pose proof (DutEdge.previous _ _ _ _ L) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [f J].
     destruct (MatchDecodeBus.take_decode _);[|exact (IH P)].
     pose proof (address _ _ _ J I) as V.
     change (0<=StqWrite.cut (word (fst(s (S j))) (id (source_addr i))) 0 6<32).
     rewrite StqWrite.cut_zero,Z.mod_small by lia. exact V. }
 change (0<=StqWrite.cut (word (fst(s(S j))) (dec Rd i)) 0 6<32) in Z.
 rewrite (proj1 (StqFastTypeQBDDecoded.links _ I)),StqWrite.cut_zero,Z.mod_small in Z by
   (try lia;exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (StqFastTypeQBDRat.cert _ I)))))).
 exact Z.
Qed.
End StqFastTypeQBWakeCsrRegs.
