import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K0N19

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,19,35⟩
def factors := Factors.ofNum 5789 11568 6531

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d56b4fa66acdd4300d56b4fa66acdd4300d56b4fa66acdd4300d76b4fa66acdd4300d76b4fa66acdd4300d76b4fa66acdd4300d96b4fa66acdd4300d96b4fa66acdd4300d96b4fa66acdd4300d1c62390058149400d16b4fa66acdd4300d3c62390058149400d36b4fa66acdd4300d5c62390058149400d56b4fa66acdd4300d7c62390058149400d76b4fa66acdd4300d9c62390058149400d96b4fa66acdd4300dbc62390058149400d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨1188,65538,0xd5b8417f241422500d5b8e16ba3c556f0000000000000000000d71c1acf8efb53a00d71e6d67e1ff6500000000000000000000d73455ae3b590f100d74895930351afb00d9006f76becc62900d3f297620583ef000d956491dc542e9600d54ce18a8bb864700d9c82abcd40a74700d5b951db6a5771b00db2eb2be330fc1c00d71ff03680d36ac00db8807860c8e33000d754c72aacdf10800db90a0cbe93af7a00cf0198cf77177920000000000000000000d9357d270b74a2d00d935ee11469d00d0000000000000000000d98f442581f169b00d9928bc79b2ba840000000000000000000d9b0b0ce964519e00d9cd490826a6b0c00d78b1151f2366dd00d75eb2b75a0565000d907a4851d40a1a00d7d4286421c471500d95f34814dee21e00d9363d743210a9200d9d1721bb056ac700d994adfe60740e400db2b4539687e02b00d9de810fd093d5000db1bcf15d7fcae000d12eb14db416497⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨1325,65538,0xd709d165937c5bd000000000000000000000000000000000000d5cac45b50206bd000000000000000000000000000000000000d35af1fcea3e4e700db0dd8615fc755700d5efb37f787626900db23906c01681b900d709d3079f5e0d300db2d2bfedf346aa00d70a99cec427f6100db1c9eaac348f2800d5d24806fe556ca00d99cfca248f9e4700d3ac53989daa8ed00d3020ca975bab9000c95f89760f64116000000000000000000000000000000000000d975b4e70c7d134000000000000000000000000000000000000d942478cdbc407d000000000000000000000000000000000000d5e4e8d71d8079300d9a4d5e22b74bc600d95caa98a9c476d00d9c76775cd6541400d975da25ff5550400d9d74abd93b2d0700d976cfe796b765800d9bec1167e4718d00d94795c45303f4100d943ebfe0744aba00d72bea163daeeb000d17da051aa30d4000cbe11fd7127d5bf⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨590,70032,0xd99957d9cd70afb00d93ec00db8093f100d9748b061ea86c700d91bd93d4a104be00d937919b39025b500d7bd376f4bca3e600d7c3637c77d2ec400d7157f65669999500d5c50362a4b55c100d337fe4a42d2da300cd242603dcafd2100c72a257daf066af⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨653,78442,0xd55d5406d4b552600d5653498ebe837900d56a6105f5fc0db00d3260bd779648bd00d34d4940f7742ea00d363a4fe168dc6e24c9a2e58f8b3d10900cdcc343b7365ca100cf46ae87ace7a5e00dba872200bb7af300d763057e79cdb8d00db5474ad174ec5300d7156af532ac92500d9e8d26c3eac8a300d56de758869b02500d9261887a2ece0900d371d512682b52000d5d14cba43fc75200cf81ca13b8e8dcd00cb973376b559fde00c342e9cf8d0109000d55e4db276829f900d5662e448db584d00d56b5ab197c95af00d3273cb4266291300d34e7a1da47234100d364d5dac38bcc524c9bb842d9edd36100cdcfe0dd8f2389500cf4884d8bac685800db5113729e2384b00d763cdbfba71aed00db0fac0d7a1f7a000d716124fab95b9900d987baa8dbb41ee00d56ee10428684f800d7dace15b3ad30f00d37305ef152957600d57c168fffbb15c00cf83a064c6c7bc700cb3dff9f326871700c34690ad0dc23da⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨888,84509,0xd1e808ae18a77c400d1f31dfee5c51cd0000000000000000000cf7e8a3b5ae567f00cfb04a2d4d9ad8f0000000000000000000c72097f4936602200c9fe9f41c69ce9a00d969daa9b82497600d5262e292bf109a00d90cc258a15ad7400d3a8191adab706e00d761e3c833c327100d1facccfe4129ed00d58706542af67e700cfd14c19e3945b500d32124ec4dca3f400cb97a7f04af360000c7cf2da73961f6500bf541bbe5b4f35b0000000000000000000d1eaff4cde5da8b00d1f61a63b6d04860000000000000000000cf81b00a4313bc300cfb3886d16d40a40000000000000000000c7316264f81a53500cb034a8426adbe000d920ddd84504dd400d5279de97eaeb2900d7af5fdbaefb64900d3aa52259531bda00d71d203df0a106000d1fdcd23b06bcc900d53d1be59e6d12400cfd499dc10ec83600d1d927168f8220700cb9bfb7c3bec5f300c774c22b1dd34e700bf58fe4caa670df⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨939,88350,0xcf3a524e420f1a7000000000000000000000000000000000000cbdfb5d12660435000000000000000000000000000000000000c3bae32b262bfa800d704aac6928f69700d1a070836ec981c00d571bb2ffe273a600d11ddbcf6de3c3800d3cceb06a55505400cf405e09cdad9ea00d1dd125ccdb421c00cd0b71cd5d0fafa00cf3dc11f0bab34400c74afb0969c784700c3e3c857336018d00bb1297944d3e656000000000000000000000000000000000000cf3d6de8b76a622000000000000000000000000000000000000cbe5d91800901fb000000000000000000000000000000000000c3d4b210b39f01e00d5a17be0b0c0bd200d1a3ccabed3ffaf00d529c100c63258900d120562b3dd907f00d374aeac6aa626f00cf4380c3af06c9600d18470f3257d0d800cd0ea0b618d8e3100cf056d81a878e5800c751fa76f49f22800c389af6e1a030c000bb19c40bdfc2723⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1020,91329,0xd30e9f353892f2f00cf0cde28a775bf500d1741e74dea5daa00cd6268bd1e77a0800cfba3fe2428851500cb73db7f5e2c12000cda946b316082d300c90f178674aa78600c9e21e501cbc16000c15ad64a5ea655e00bf4d4e87d4bf87000b51d3fbafff8496⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨901,94526,0xc7602a95a5a0dc000c76d532d8dda3d800c775f792e024deb00c35f9a3b2c2e44900c3ac4547891e87b00c3d7f480f8204ec00b94ddc4f79b5c9000bd163edbb7b84af00bd819c857cbbdfe00cf91fe7b3fe8bcc00cb385b81023613800cf079fa99a11e0300c9883d9be6e7bcc00cd24c27783fbfba00c77bdadd39e890900c9f75d8926d99db00c3f3acfa192587400c5b556b563686c100bdc351f9dde5a2700bb191cd89172adc00b168bd9595730c100c7627b24e1a52b000c76fa3bcc9de8c800c77848221c292dc00c3636b5b937e19900c3b01667f06e5cc00c3dbc5a15f7023d24b96a25e4d22e43600bd1ac1ad5a6f46300bd861f571f72db200cfb5fe0eb166f0800cb39e0ef710dade00cf2150b7eeb1bd600c98a4854d5cc9c800cd435e39acfa7a600c77e2b6c75ecdfa00cb19f00e3293a5700c3f77e1a80755c400c7005aa062da03600bdc7d4cb809c9db00bb422dc5f9d6af600b17079300ac2a61⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨773,97512,0xc359727ee40096600c3669c64f8a62df0000000000000000000bf542f1dfa0465d00bfa383ff282abbe0000000000000000000b5cbe462cf24f0400b9435d636b0633100cbabec5f8fb53a300c7482e42ab16ce300cb0f96c015d0fa400c58db89526e7f5000c9226e15564920d00c36fccb2ed3010400c5e7ceaf441f87900bfd8aa963fd3fea00c1d4c8ab091afce00b9f0f479defc04900b741e12472e61c100ad90aecda4c62820000000000000000000c362ff3d94e36a600c37036d79a73be70000000000000000000bf6334b2294ba8800bfb2d7e989d0e530000000000000000024b72dbc39c925c4200b95aa816f33f90e00cf991e3c5ca483600c74f07771fac88800cf03a76024db8b200c596a1247f1988300cd15aabee63e6a200c379707b7ecd70f00c9d25eda106125100bfe830364e0f72200c5c02ed984f48d600bb048c6f7f371c700bb33bbff98d97f600adb463c6159a251⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1382,99269,0xbf56bb3d7c00e2b000000000000000000000000000000000000bb73938e3947367000000000000000000000000000000000000b3565ac46a75d4200c7aca18b512697c00c3463994eb98f4900c70b6e7f888ef0400c184929c1ea48fe00c51988a583b813a00bf61672f1657a2700c1d750a200c7a7200bbbdd6b1cb3e3ec00bddb483cf203f2000b5abf96b3ede2ff00b3425f1965bc02800a959f2a5cef233e000000000000000000000000000000000000bf68b81088bb65f000000000000000000000000000000000000bb90e0acba79158000000000000000000000000000000000000b3d43928ebeda3c00cb99cb71f1d5a5c00c3534cab3e9683800c9ff5bc8db9d50900c19580f23c100a500c90d29643dae3cb00bf738ff7e549e8200c5c29a56e23ee1200bbdc1fb155bd7ea00c1c66550446145900b5e374a6b46134f00b734346b88037f600a9c5aa9c7400778⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1816,100173,0xc78e826ccd7b92300bf50498b0df10df00c5eca75c1c40d9a00bd8f012e757e4da00c50033ea207eb7f00bb69a4b7f136ec500c1a41b05343f60000b7b8b80fcfd5e5200bd92ddbe25a9a8100b15f00c8b1a4cc600b306728e513000000a54d61d45ce5c67⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1045,131066,0xb987947f2d0b61300b999a4e086a7c7600b9a58209a9fd4d100b5212ffec760f8100b55f6e17669386700b582e51f3d2261724a9edc6528c1e30b00ad893b94b96be3c00af11663f1c9625b00c55d20490dfe3d500bf667a998ced35d00c349aa0153a98d200bd412cc5f75e7a200c101fcf73d5828100b9ad973c285815800bd3b7afce77b6ea00b59966596b88b9b00b7aef9c0012010b00af406429462d69b00abdc879264b2e4200a17c27d49037422⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨206,127584,0xb565e2473d5462300b575d492fac4b4d0000000000000000000b119d12724faf7d00b15a8592b621bfc0000000000000000024a7351d61d55155200a9bb4ad78a390b600c127362a254aad600bb2b604b2e92df200bf1e51a83bbe45a00b9141b4b79f895c00bbd0989b20ec6a600b580ff42dabdd6700b92d8680027cdab00b185dcb8dfb969b00b3d81410eae8cd400ab5957b65ebc25000a7d5a66fff7d41c009d8e0a889fac892⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨257,125296,0xb15ad57fd37d34c000000000000000000000000000000000000ad3343db5f45649000000000000000000000000000000000000a3b702042d48a6800bd03982744cbf0d00b70813b277b2ca800bb00e1e97d70c7e00b3f2674a60579fb00b7acb12b54271f800b166ce992dca5e400b5204f5ab8ab5fa00ad700e85102b47b00afdcfc92df2c10e00a71f34c6af993d500a3d8eccac394e0300994a050a563b07f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨301,124026,0xb7ddb986cdc24e700b1e52d09b23d33f00b5dd5a787f59ac400afce73fd884277000b3918fddeea6a1c00ad4e57126cf65eb00b10bd608060193600a9417d7e31dd66000aba162acc4c964700a13882d8cd8461e009f8ac1f05ab832300935f0c87f07eef1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨209,124525,0xa9138b96a02aa7b00a91f6051aaa197200a9272580ae2cffd00a3975d6a66bc69200a3f2494cfe4947f00a5130bca910e00724991c0f4a1026f48009beadf6c7f22eda009d562d28e043fe100b3c069a2dcf17b900adc35fdcc7149e600b1bc6564c687a7200aba92a54cd144c900af6e1fc0581d74e00a92c70b85c0bae900abd03f1e1ed38ee00a5237bacee155e200a7318691516e0b5009d9161d1df84215009b13b604e37d8bb008fc6946f1a600f8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨165,125380,0xa3fc3b61d9b562300a509005737ba62200000000000000000009f7fbc73744e2f4009fdd0bd3ceb581700000000000000000249581cd762ac80fc009917c8ae1592cdc00af9ccfe99318b7700a99c3ef42e794a200ad96be5f9f88c5f00a78254477967ad600ab4eaa039feba7800a5109d96f30c78100a7b1093b5cdd47c00a10dcb76c895a6800a3421203bc846600099b3334c3b61b230097327c7f0e444fc008bf126eb97741dc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨218,125535,0x9fe6bf329f3707a0000000000000000000000000000000000009b9a194439ede2e00000000000000000000000000000000000093179f27ca4572b00ab7b624df51816000a5792d18aa5a3fe00a975f62845a5fc400a36223b1d2222e500a73561b69271635009ff766fa8d5484d00a396f8c61ad8838009bf09cc90606075009f40fa94307596200956cd7e294a059c009337e63333682db0087a188a44cb7849⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨264,125604,0xa7601a3ad13744600a15c28d7264df8a00a55acc8377de849009f469edbc02deb400a31e34f25b8f206009bcd51d3d3150a3009f73573a8d6d10c0097a97afdfde621c009b170b119817d08008f910a08839bd9f008f05161195e47960081c11fbbacd4494⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨173,126672,0x9775d282ab05e790097862586e841c78009790de2f7ec023600930cd19c91b60f5009348fbffe4f018100936b4411f42790c248773a99a6fcd102008b3ca0b1bf75a89008bb8c5b121551e400a3478c83c262e5d009d40ac2f5b26b1f00a13eba3a0f8ec43009b2830b8650f859009f00e2b59d2c9300097982c1a5f12ad8009b3d5431312c2b3009381050cbfee176009597299dc356f15008d025ff6a5edb5600896e069693c511a007f253aeb9d139ae⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨130,127590,0x9355d4e23d88db6009364b4271a2fc4300000000000000000008df9262b6682d0c008f3a42c6a76f239000000000000000002483fc55a7758e58000876a7de262e9351009f295c7690ebfca009921033274c5297009d1fc19ab355de3009709cca33c9419a0099d02be5ee6787a00936f1c01d2d3d6a0097261605b7ad51d008f639c17b6611800091ac76dc32ca2120089191fc724bcd290085982b82e3c6fe4007b431f180eeccc5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨178,127567,0x8f45e05e6f8b67f0000000000000000000000000000000000008b0dbcd0542c97f0000000000000000000000000000000000008171d3b785893d5009b0ded47c38fcbf009505909a3527f57009905c82d3f1c7f00091e311276e260cf0095a9c1a2eabe578008f512b78ea033f20093133a105889b54008b46dfdb22895c0008daaf5c2386898c0083da7152d367da70081a2396a1166b230077132fc98ec1a4c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨211,127417,0x95f060b769165b9008fdf3c9300eb06e0093e1f385a08739e008dbb1ba58146365009187ed8223cc650008b3436a2ff8933e008df54c088fc2d920087186416d53f513008974449459eda36007f0a88d602e6a0a007d6376396b3e480007132ba32e10b292⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨98,128273,0x85f40af851534e2008704ed89cbd3e2b00870c17476c3e00e008165724113687e40081b4be8e3a2c36b0081e1ed63eda5a4e24770049f865e70240079a9967cea61449007b274d3396cd19e0091cabe75d1d486e008bb7716835d1e7a008fb8e9418dd310f008990e6b626a1bf6008d5f0ec85702f97008710f89822408950089ad057b9db2dd20081fe9949f6c6d8d00851255bb005bc09007b59cc03ec6e32c00790228b28bdcdd3006d9f1e99377da2e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨66,128945,0x81cada52e12985a0081debcd791ed1c100000000000000000007d52e6547fdaf2a007da47441c8f7efa000000000000000002473643059a95e3e10075ec27a70c341ff008d9e703e1e52eaa00878b2c5414e27b4008b8cfc296abcd5c008567ce94fb82bb000893d28d2607927a0081eca67f47200b900858eeaa6acd6c30007ddb1c9e31f3d0d008122745471527af00777b484f56c61b0007524625747a01560069ccb98b44cbefb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨120,128673,0x7db7a07ef162a17000000000000000000000000000000000000796ca32cb1795590000000000000000000000000000000000007105d030e39be2900897760f2a33534a008365b20935f7012008769161d69fb4e6008147b65e95cdbbb0085238decd1766ca007dc6c1564f79ee700817725c1f7c79060079b86e22382af3b007d2357f811c7dff0073442c47deb477d00712c6d5e08eadb600658acf6374f49ba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,128303,0x855924efa0e5917007f485c60481cec700834cf6dece07368007d2dc81cd044d4f00810d648efeede970079a24651bcf92ad007d57b287d26ffa500757d97818390f0d0079003838d2464d5006d7963e59aab7ad006bf433c6faf1b72005fc2b325fdb2274⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,128818,0x7554fb3e4088ae200756326c296e175800756c9b9522571c4006fef15ced477ff200712b9654fd35d55007149025757988140065169c650925c1200691f16fc3f47b4b00698c079076bf72c00813c46cc634c119007b2be4febf9f612007f2e703255a95a70079103cc3d6586a3007be056f40d5ecaf007572deba1c6f4e90079254577b18d40a00715b7fd7becde90007379ae58a04152f0069d11fc470fe88d00656cee4b8937c600055298c1f7ebdade⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,129274,0x7131a0de1c5de5800713ebda003d31c700000000000000000006bbe99e4bf91c76006d15a4e96fbf4d500000000000000000005f9a6ca1ceb8fe100651c8407f7d64c2007d17bc1fc3276490077087681379761f007b0ad13a7b9edaa0073df8df77cc1e7f0077a918eccfbca95007147cd556f3abb100750a00170c25701006d39764e55120cf006f7c88d5f61daed0065cf1d129a13a23005b282a2d7a62ac4004b24c230cb84f65⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,129060,0x6d1b4da274ed89000000000000000000000000000000000000067c1e6d72b1b53f0000000000000000000000000000000000005b9361b593b9cb60077eea0b0c4874270071d3f47d07dcac20075d92e4e99ed909006faa0e4175c6c1c00737b6fad89a7736006d2519e61c7cc37006fe0c67a8fdf4300069134a1a0fe91f4006b6399db49520fd00614abfbb47b3af0004f5b1448457e51000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,129008,0x73b70a30df4a6cc006d9f7023627490d0071a3a2f8f8c0bf8006b797f4db072cd3006f4e6074509da400067ffe7036578bc1006b9c3f6d7930d1f0063b01a21310dccd0067138cc6d0fa4970057d4cd8d454e3220000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,130417,0x636e810dc089e280063862c15c581bbf00639392ba6dbb87c005d8f56d14c049ae005f1147f6343e09e005f35857d0cdc6cd004f21a2e0ae389740053622e7e411ba6d0053e4dd7ceba520d006f800c26e812a8a006969aadb9ffec8a006d68e7205071fd40067412e69441add8006b144d1f6680eb800639cb44c85832070067372585773a528005f4c6a953ab5761006125096cf4779370055190feee4b9d860000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,132640,0x5f237a45179f474005f3606e678c0ffc00000000000000000005916f4337878a9300599b369be4c12b3000000000000000000049b45524bd3028f004f6d3894757d4bb006b4080b0abe18a900652b91b72c3ba7000692793ffdc9a7fa0063045eb5db075a00065b9765af0ac9a2005f424a68f4147700061e7bf26e03c2b80059ec96da4b5c33a005be9972255ab662005121d295ebf3b520000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,134553,0x59d03fa2542d72d00000000000000000000000000000000000053d1c1f3307b38d00000000000000000000000000000000000045c1eebac1a35060067013fa89865887005fddd2266a287250063d3271a50e5cee005d980a03ad01830006155b0e42f3ca800059e95b5e9a5c0cc005d71b2d319550260055576b86fdca57b0057891a8d564d354004bb49d03cd10f730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,136424,0x618efb92967d4c4005b703d1d755c42b005f646e9ef7729630059346999aeb52e4005bfbf47c36986bf0055627814f828822005906b8ea1f2384c004f9600000bbad46005313b04a40a90e800430cf12787e83ae0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling9 : ℕ := 71550651745259741469648603214182079826386200740776378368
theorem bound9 : Shared factors (atLoad row 9) ceiling9 :=
  h0.shared (n := 9) (by decide) ceiling9 (by decide +kernel)

def ceiling10 : ℕ := 94265071634304249750789582653890463383792510448909156352
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 121251355891769796840468260566740880672657757743156297728
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 152894409297539309622814765245138954441334099120265348892
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 189588511819164647577712390386122895801448684560111290486
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 231738152167607868490417268969835110886525389859411416714
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 279759045060788802012320724304218416201408274151110059929
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 334079327710060988492151881829958404662794378384058258179
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 395140931739925910579049535989977242407117387348758119521
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 463401127531515885660501615327685484634920978618421706687
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 539334238831855424750039205282195499983622106361477696852
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

#print axioms bound9
end Fast.ShareR35K0N19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
