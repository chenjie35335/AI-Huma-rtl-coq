From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
Module ResetZero.
Import ExDivZero Unique.
Definition marked t k:=match k with Zpos j=>mem j t | _=>false end.
Definition mark t k:=match k with Zpos j=>add j t | _=>t end.
Definition nz e:= match ExDivShape.literal e with
 |Some (w,v)=> negb (v mod 2^w =? 0)
 |_=>false end.
Definition binary op a b nonzero:= match op with
 |VBinBAnd|VBinLAnd=>a||b
 |VBinBOr|VBinLOr=>a&&b
 |VBinShl|VBinShr=>a
 |VBinEq=>a&&nonzero
 |_=>false end.
Fixpoint clear (m:store) (t:trie) (rst:bool) (x:RV.expr):option bool:=
 match x with
 | VExprPriLiteral _ => match ExDivShape.literal x with Some (_,v)=>Some (v=?0)|_=>None end
 | VExprId k=> if k=?2 then Some rst else
    match get m k with Some (_,_,RV.Eqn _ _ _ None _)=>Some (marked t k)|_=>None end
 | VExprBinOp op l r=>match clear m t rst l,clear m t rst r with
    | Some a,Some b=>Some (binary op a b (nz r))|_,_=>None end
 | VExprUniOp VUniOr y=>clear m t rst y
 | VExprCond a b c=> match clear m t rst a,clear m t rst b,clear m t rst c with
    | Some p,Some q,Some r=> Some ((p||q)&&r) |_,_,_=>None end
 | VExprPriSelectConstRange a b c=>match clear m t rst a,clear m t rst b,clear m t rst c with
    |Some p,Some _,Some _=>Some p|_,_,_=>None end
 | VExprCast a b=>match clear m t rst a,clear m t rst b with
    |Some _,Some p=>Some p|_,_=>None end
 |_=>None end.
Definition test m t rst ff k:=
 match get m k with Some (_,_,RV.Eqn _ _ clock None x)=>
   Bool.eqb ff clock && match clear m t rst x with Some true=>true|_=>false end
 | _=>false end.
Fixpoint run m rst t ks:= match ks with
 | []=>true
 | k::xs=>test m t rst false k && run m rst (mark t k) xs end.
Definition batch m before flops after:=
 run m true Leaf before &&
 forallb (test m (fold_left mark before Leaf) true true) flops &&
 run m false (fold_left mark flops Leaf) after.
End ResetZero.
