From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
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

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutPipelineRpPins.
From Huma Require Import HumaDutNpcDeepLdRotate.
From Huma Require Import HumaDutPipelineRpFlops HumaDutNpcDeepLdGate HumaDutNpcBankCheck.
Module NpcDeepLdIqRpKill.
Import PipelineRpPins PipelineRpFlops.
Definition kills:=(ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 155505 288 203)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 155050 288 202))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 154645 288 201)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 154244 288 200)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 153836 288 199)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 153436 288 198))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 153034 288 197)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 152637 288 196))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 152227 288 195)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 151792 288 194))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 151367 288 193)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 150981 288 192)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 150583 288 191)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 150196 288 190))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 149792 288 189)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 149356 288 188)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 148921 288 187)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 148539 288 186))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 148140 288 185)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 147756 288 184)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 147356 288 183)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 146921 288 182))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 146483 288 181)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 146099 288 180))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 145696 288 179)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 145317 288 178))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 144914 288 177)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 144478 288 176)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 144043 288 175)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 143654 288 174))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 143253 288 173)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 142865 288 172))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 142472 288 171)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 142045 288 170))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 141608 288 169)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 141204 288 168)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 140811 288 167)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 140414 288 166))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 140019 288 165)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 139607 288 164))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 139173 288 163)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 138753 288 162))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 138364 288 161)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 137966 288 160)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 137581 288 159)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 137174 288 158))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 136737 288 157)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 136304 288 156)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 135923 288 155)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 135523 288 154))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 135137 288 153)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 134738 288 152)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 134302 288 151)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 133865 288 150))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 133479 288 149)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 133081 288 148))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 132702 288 147)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 132326 288 146))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 131911 288 145)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 131507 288 144)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 131110 288 143)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 130695 288 142))))
 (ArbBus.Cat (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 130280 288 141)))
 (ArbBus.Wire 1 (NpcDeepLdRotate.whole (L 129867 288 140))))))))).
Lemma valid:ArbBus.valid kills.
Proof. apply (NpcBankCheck.bus_ok (map (fun n=>Nat.eqb n 288) (seq 0 289))). vm_compute;reflexivity. Qed.
Lemma field q:0<=q<64 ->
 ArbBus.field kills q 1=Some (Some (NpcDeepLdRotate.whole (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))).
Proof.
 intro Q. replace q with (Z.of_nat (Z.to_nat q)) by lia.
 remember (Z.to_nat q) as i. assert (I:(i<64)%nat) by lia.
 do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma wires i:(i<4)%nat -> drives (empty i) 1 (VExprBinOp VBinShr (ArbBus.expr kills)
  (VExprBinOp VBinMul (op (pos i)) (RV.num 1))).
Proof. intro I. do 4 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma size:ArbBus.width kills=64. Proof. reflexivity. Qed.
Local Opaque NpcDeepLdGate.route kills.
Lemma tested d st i:observed d st -> (i<4)%nat ->
 flag st (id (empty i))=flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route (posn st i)))).
Proof.
 intros H I. pose proof (wires _ I) as D.
 destruct (wiring _ I) as (_&_&_&_&W&P0).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [T F].
 pose proof size as K.
 pose proof (ArbBus.evaluate _ _ _ H valid) as X. rewrite K in X. destruct X as [B E].
 set (z:=ArbBus.val st kills) in *. set (q:=word st (id (pos i))) in *.
 assert (P:rd d st (id (empty i))=value 1 (Z.shiftr z q mod 2^1)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
   unfold op,node. cbn [evalExpr]. unfold rd in F. rewrite F.
   change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (z mod 2^64) (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr z q mod 2^1)).
   rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag at 1. rewrite (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D) P).
 assert (R:q=posn st i) by (unfold q,posn;now rewrite P0).
 change (0<=q<64) in T.
 pose proof (ArbBus.slice d st kills q 1 _ H valid ltac:(lia) ltac:(lia) ltac:(rewrite K;lia) (field q T)) as V.
 rewrite <- R. change (bitSlice z q (q+1)=word st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))) in V.
 unfold flag. rewrite <- V. rewrite bitSlice_alt by lia.
 unfold bitSlice'. replace (q+1-q) with 1 by lia. now rewrite Z.shiftr_div_pow2 by lia.
Qed.
End NpcDeepLdIqRpKill.
