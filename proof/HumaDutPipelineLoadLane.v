From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack.
Import Frame NativeStore Pack.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutUValue HumaDutPriority HumaDutLdTrace
 HumaDutSlotsBank4 HumaDutCapture3 HumaDutPc HumaDutEdge HumaDutExLoadFields.
Module PipelineLoadLane.
Import LoadLogic.
Lemma selected init env s j:DutTrace.legal init env s (S j) ->
 word (fst(s(S j))) 103971=ExLoadFields.read s j (Slots.slot (env(S j))) 6 32.
Proof.
 intro L. pose proof (proj2 (Priority.capture _ _ _ _ L _ _ ld_data_checked ld_data_ff)) as U.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 rewrite <- (proj2 (proj2 (ExLoadFields.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I))).
 rewrite <- (proj2 (proj2 (proj2 (LdTrace.table _ _ I)))).
 unfold word. unfold DutTrace.signal in U. cbn [out_id width ld_data] in U. exact (f_equal (fun y=>match y with Sret v=>zof (hbits v) | _=>0 end) (proj2 U)).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma shift :
 word st 7232 = Z.shiftr (word st 103971) (parts (bitSlice (word st 212477) 0 2) 0 2 3) mod 2^32.
Proof.
 pose proof (proj2 (PhysicalPc.get d st H 103971 32 105 91 ltac:(vm_compute;auto))) as W.
 pose proof (proj2 (good_tap _ _ H 2 (Tap 212477 32 (Some 0) 826 343) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as X.
 pose proof (join_value d st 2 3 _ (RV.lit 3 0) _ 0 ltac:(lia) ltac:(lia) X eq_refl) as B.
 apply (UValue.pin_value _ _ H 7232 826 489 _ ltac:(vm_compute;auto)).
 apply (compute _ _ H 7232 32 826 489 (VExprBinOp VBinShr (node 103971)
  (join 5 3 (tap_expr 2 (Tap 212477 32 (Some 0) 826 343)) (RV.lit 3 0))) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in B |- *. replace (2+3) with 5 in B by reflexivity. rewrite B. unfold node. cbn [evalExpr]. unfold rd in W. rewrite W.
 set (u:=parts (bitSlice (word st 212477) 0 2) 0 2 3).
 change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (word st 103971 mod 2^32) (u mod 2^5)) 32 false) (Build_SZ (2^32-1) 32 false))) = value 32 (Z.shiftr (word st 103971) u mod 2^32)).
 assert (U:0<=u<2^5).
 { unfold u. pose proof (bitSlice_bounds 0 2 (word st 212477)) as T.
   change (0<=bitSlice (word st 212477) 0 2<4) in T.
   remember (bitSlice (word st 212477) 0 2) as z. assert (z=0 \/ z=1 \/ z=2 \/ z=3) as [->|[->|[->| ->]]] by lia;vm_compute;split;congruence. }
 pose proof (proj1 (PhysicalPc.get d st H 103971 32 105 91 ltac:(vm_compute;auto))) as M.
 rewrite (Z.mod_small _ _ M),(Z.mod_small _ _ U).
 assert (R:0<=Z.shiftr (word st 103971) u<2^32).
 { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 u ltac:(lia) ltac:(lia)).
   split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 rewrite mask by lia. rewrite (Z.mod_small _ _ R). reflexivity.
Qed.
End Circuit.
End PipelineLoadLane.
