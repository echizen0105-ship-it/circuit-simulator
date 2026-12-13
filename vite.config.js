import { defineConfig } from 'vite'
import react from '@vitejs/plugin-react'

// https://vite.dev/config/
// GitHub Pages では https://ユーザー名.github.io/circuit-simulator/ で公開されるので、
// 本番用に作るとき（build）だけ、置き場所を /circuit-simulator/ にする
export default defineConfig(({ command }) => ({
  base: command === 'build' ? '/circuit-simulator/' : '/',
  plugins: [react()],
}))